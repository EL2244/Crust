-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.Frame
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::params::{rime_earned::params::Row}::k2]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.k2 (self : params.Row) : Result Std.Usize := do
  let p ← mldsa.params.Set.params self.set
  ok p.k

/-- [rime_earned::params::{rime_earned::params::Row}::scored]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.scored (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.k2 self
  i - 1#usize

/-- [rime_earned::params::{rime_earned::params::Row}::l1]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.l1 (self : params.Row) : Result Std.Usize := do
  let p ← mldsa.params.Set.params self.set
  ok p.l

/-- [rime_earned::params::CELL]
    Source: 'rime-earned/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.params.CELL : Std.U32 := 523776#u32

/-- [rime_earned::params::{rime_earned::params::Row}::coarse_step]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.coarse_step (self : params.Row) : Result Std.U32 := do
  params.CELL / self.l

/-- [rime_earned::params::{rime_earned::params::Row}::fine_step]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.fine_step (self : params.Row) : Result Std.U32 := do
  let i ← params.CELL / self.l
  i / self.ratio

/-- [rime_earned::params::{rime_earned::params::Row}::places]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.places (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.k2 self
  256#usize * i

/-- [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Size}::clone]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Size.Insts.CoreCloneClone.clone
  (self : params.Size) : Result params.Size := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.k)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.v)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneI64 self.w
  ok { k := i, v := i1, w := v }

/-- Trait implementation: [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Size}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Size.Insts.CoreCloneClone : core.clone.Clone params.Size := {
  clone := params.Size.Insts.CoreCloneClone.clone
}

/-- [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Kind}::clone]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Kind.Insts.CoreCloneClone.clone
  (self : params.Kind) : Result params.Kind := do
  ok self

/-- [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Row}::clone]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  let i ← lift (core.clone.impls.CloneU8.clone self.number)
  let k ← params.Kind.Insts.CoreCloneClone.clone self.kind
  let s ← mldsa.params.Set.Insts.CoreCloneClone.clone self.set
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.t)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.n)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.h)
  let i4 ← lift (core.clone.impls.CloneU64.clone self.b1)
  let i5 ← lift (core.clone.impls.CloneU64.clone self.bw)
  let i6 ← lift (core.clone.impls.CloneU64.clone self.ba)
  let i7 ← lift (core.clone.impls.CloneU64.clone self.bb)
  let i8 ← lift (core.clone.impls.CloneU32.clone self.l0)
  let i9 ← lift (core.clone.impls.CloneU32.clone self.l)
  let i10 ← lift (core.clone.impls.CloneU32.clone self.ratio)
  let i11 ← lift (core.clone.impls.CloneU32.clone self.fine)
  let i12 ← lift (core.clone.impls.CloneUsize.clone self.m)
  let i13 ← lift (core.clone.impls.CloneUsize.clone self.hw)
  let i14 ← lift (core.clone.impls.CloneUsize.clone self.ha)
  let i15 ← lift (core.clone.impls.CloneUsize.clone self.hb)
  let i16 ← lift (core.clone.impls.CloneU64.clone self.cw)
  let i17 ← lift (core.clone.impls.CloneU64.clone self.ca)
  let i18 ← lift (core.clone.impls.CloneU64.clone self.cb)
  let i19 ← lift (core.clone.impls.CloneU32.clone self.d0)
  let i20 ← lift (core.clone.impls.CloneU32.clone self.cap)
  let i21 ← lift (core.clone.impls.CloneU32.clone self.s0)
  let i22 ← lift (core.clone.impls.CloneUsize.clone self.ng)
  let i23 ← lift (core.clone.impls.CloneUsize.clone self.nk)
  let i24 ← lift (core.clone.impls.CloneUsize.clone self.listed)
  let i25 ← lift (core.clone.impls.CloneU32.clone self.peak)
  let i26 ← lift (core.clone.impls.CloneU32.clone self.squares)
  let i27 ← lift (core.clone.impls.CloneUsize.clone self.k)
  let i28 ← lift (core.clone.impls.CloneU64.clone self.price)
  let i29 ← lift (core.clone.impls.CloneU64.clone self.ceiling)
  let i30 ← lift (core.clone.impls.CloneU64.clone self.lm)
  let i31 ← lift (core.clone.impls.CloneU64.clone self.x1)
  let i32 ← lift (core.clone.impls.CloneU64.clone self.x2)
  let i33 ← lift (core.clone.impls.CloneU64.clone self.p1)
  let i34 ← lift (core.clone.impls.CloneU64.clone self.p2)
  let i35 ← lift (core.clone.impls.CloneU64.clone self.gam)
  let i36 ← lift (core.clone.impls.CloneU32.clone self.nb1)
  let i37 ← lift (core.clone.impls.CloneU32.clone self.nb2)
  let i38 ← lift (core.clone.impls.CloneU64.clone self.chi)
  let i39 ← lift (core.clone.impls.CloneU64.clone self.a1)
  let i40 ← lift (core.clone.impls.CloneU64.clone self.a2)
  let i41 ← lift (core.clone.impls.CloneU64.clone self.nr)
  let i42 ← lift (core.clone.impls.CloneU64.clone self.fm)
  let i43 ← lift (core.clone.impls.CloneU32.clone self.fe)
  let i44 ← lift (core.clone.impls.CloneU64.clone self.nc)
  let i45 ← lift (core.clone.impls.CloneU64.clone self.lv)
  let i46 ← lift (core.clone.impls.CloneU64.clone self.dl)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.counts
  let v1 ← alloc.vec.CloneVec.clone params.Size.Insts.CoreCloneClone self.sizes
  ok
    {
      number := i,
      kind := k,
      set := s,
      t := i1,
      n := i2,
      h := i3,
      b1 := i4,
      bw := i5,
      ba := i6,
      bb := i7,
      l0 := i8,
      l := i9,
      ratio := i10,
      fine := i11,
      m := i12,
      hw := i13,
      ha := i14,
      hb := i15,
      cw := i16,
      ca := i17,
      cb := i18,
      d0 := i19,
      cap := i20,
      s0 := i21,
      ng := i22,
      nk := i23,
      listed := i24,
      peak := i25,
      squares := i26,
      k := i27,
      price := i28,
      ceiling := i29,
      lm := i30,
      x1 := i31,
      x2 := i32,
      p1 := i33,
      p2 := i34,
      gam := i35,
      nb1 := i36,
      nb2 := i37,
      chi := i38,
      a1 := i39,
      a2 := i40,
      nr := i41,
      fm := i42,
      fe := i43,
      nc := i44,
      lv := i45,
      dl := i46,
      counts := v,
      sizes := v1
    }

/-- [rime_earned::params::{rime_earned::params::Row}::wide]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.wide (self : params.Row) : Result params.Row := do
  let twin ← params.Row.Insts.CoreCloneClone.clone self
  ok { twin with ba := self.bw, l := self.l0, ha := self.hw, ca := self.cw }

/-- [rime_earned::params::{rime_earned::params::Places}::row]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.row
  (self : params.Places) (x : Std.Usize) : Result Std.Usize := do
  let i ← x / self.m
  1#usize + i

/-- [rime_earned::params::{rime_earned::params::Row}::refined]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.refined (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.scored self
  i * self.m

/-- [rime_earned::params::{rime_earned::params::Row}::steps]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.steps (self : params.Row) (p : Std.Usize) : Result Std.U32 := do
  if p < 256#usize
  then ok self.l0
  else ok self.l

/-- [rime_earned::params::MOST_M]
    Source: 'rime-earned/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.params.MOST_M : Std.Usize := 41#usize

/-- [rime_earned::params::MOST_SCORED]
    Source: 'rime-earned/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.params.MOST_SCORED : Std.Usize := 7#usize

/-- [rime_earned::params::RESPONSES]
    Source: 'rime-earned/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.params.RESPONSES : Std.Usize := 4#usize

/-- [rime_earned::params::FIELDS]
    Source: 'rime-earned/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.params.FIELDS : Std.Usize := 49#usize

/-- Trait implementation: [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Kind.Insts.CoreCloneClone : core.clone.Clone params.Kind := {
  clone := params.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::params::{impl core::marker::Copy for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Kind.Insts.CoreMarkerCopy : core.marker.Copy params.Kind := {
  cloneInst := params.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [rime_earned::params::{impl core::marker::StructuralPartialEq for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Kind := {
}

/-- [rime_earned::params::{impl core::cmp::PartialEq<rime_earned::params::Kind> for rime_earned::params::Kind}::eq]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : params.Kind) (other : params.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [rime_earned::params::{impl core::cmp::PartialEq<rime_earned::params::Kind> for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
impl_def params.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  params.Kind params.Kind := {
  eq := params.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Kind.Insts.CoreCmpPartialEqKind
}

/-- [rime_earned::params::{impl core::cmp::Eq for rime_earned::params::Kind}::assert_fields_are_eq]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::params::{impl core::cmp::Eq for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Kind.Insts.CoreCmpEq : core.cmp.Eq params.Kind := {
  partialEqInst := params.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := params.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Kind}::fmt]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Kind.Insts.CoreFmtDebug.fmt
  (self : params.Kind) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | params.Kind.Fixed => core.fmt.Formatter.write_str f (Rust.toStr "Fixed")
  | params.Kind.Pieces => core.fmt.Formatter.write_str f (Rust.toStr "Pieces")
  | params.Kind.Groups => core.fmt.Formatter.write_str f (Rust.toStr "Groups")

/-- Trait implementation: [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Kind}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Kind.Insts.CoreFmtDebug : core.fmt.Debug params.Kind := {
  fmt := params.Kind.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Row}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Size}::fmt]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Size.Insts.CoreFmtDebug.fmt
  (self : params.Size) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.k
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.v
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugI64))
      self.w
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Size") (Rust.toStr "k")
    dyn (Rust.toStr "v") dyn1 (Rust.toStr "w") dyn2

/-- Trait implementation: [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Size}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Size.Insts.CoreFmtDebug : core.fmt.Debug params.Size := {
  fmt := params.Size.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Row}::fmt]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.Insts.CoreFmtDebug.fmt
  (self : params.Row) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU8 self.number
  let dyn1 := Dyn.mk _ params.Kind.Insts.CoreFmtDebug self.kind
  let dyn2 := Dyn.mk _ mldsa.params.Set.Insts.CoreFmtDebug self.set
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.t
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.n
  let dyn5 := Dyn.mk _ core.fmt.DebugUsize self.h
  let dyn6 := Dyn.mk _ core.fmt.DebugU64 self.b1
  let dyn7 := Dyn.mk _ core.fmt.DebugU64 self.bw
  let dyn8 := Dyn.mk _ core.fmt.DebugU64 self.ba
  let dyn9 := Dyn.mk _ core.fmt.DebugU64 self.bb
  let dyn10 := Dyn.mk _ core.fmt.DebugU32 self.l0
  let dyn11 := Dyn.mk _ core.fmt.DebugU32 self.l
  let dyn12 := Dyn.mk _ core.fmt.DebugU32 self.ratio
  let dyn13 := Dyn.mk _ core.fmt.DebugU32 self.fine
  let dyn14 := Dyn.mk _ core.fmt.DebugUsize self.m
  let dyn15 := Dyn.mk _ core.fmt.DebugUsize self.hw
  let dyn16 := Dyn.mk _ core.fmt.DebugUsize self.ha
  let dyn17 := Dyn.mk _ core.fmt.DebugUsize self.hb
  let dyn18 := Dyn.mk _ core.fmt.DebugU64 self.cw
  let dyn19 := Dyn.mk _ core.fmt.DebugU64 self.ca
  let dyn20 := Dyn.mk _ core.fmt.DebugU64 self.cb
  let dyn21 := Dyn.mk _ core.fmt.DebugU32 self.d0
  let dyn22 := Dyn.mk _ core.fmt.DebugU32 self.cap
  let dyn23 := Dyn.mk _ core.fmt.DebugU32 self.s0
  let dyn24 := Dyn.mk _ core.fmt.DebugUsize self.ng
  let dyn25 := Dyn.mk _ core.fmt.DebugUsize self.nk
  let dyn26 := Dyn.mk _ core.fmt.DebugUsize self.listed
  let dyn27 := Dyn.mk _ core.fmt.DebugU32 self.peak
  let dyn28 := Dyn.mk _ core.fmt.DebugU32 self.squares
  let dyn29 := Dyn.mk _ core.fmt.DebugUsize self.k
  let dyn30 := Dyn.mk _ core.fmt.DebugU64 self.price
  let dyn31 := Dyn.mk _ core.fmt.DebugU64 self.ceiling
  let dyn32 := Dyn.mk _ core.fmt.DebugU64 self.lm
  let dyn33 := Dyn.mk _ core.fmt.DebugU64 self.x1
  let dyn34 := Dyn.mk _ core.fmt.DebugU64 self.x2
  let dyn35 := Dyn.mk _ core.fmt.DebugU64 self.p1
  let dyn36 := Dyn.mk _ core.fmt.DebugU64 self.p2
  let dyn37 := Dyn.mk _ core.fmt.DebugU64 self.gam
  let dyn38 := Dyn.mk _ core.fmt.DebugU32 self.nb1
  let dyn39 := Dyn.mk _ core.fmt.DebugU32 self.nb2
  let dyn40 := Dyn.mk _ core.fmt.DebugU64 self.chi
  let dyn41 := Dyn.mk _ core.fmt.DebugU64 self.a1
  let dyn42 := Dyn.mk _ core.fmt.DebugU64 self.a2
  let dyn43 := Dyn.mk _ core.fmt.DebugU64 self.nr
  let dyn44 := Dyn.mk _ core.fmt.DebugU64 self.fm
  let dyn45 := Dyn.mk _ core.fmt.DebugU32 self.fe
  let dyn46 := Dyn.mk _ core.fmt.DebugU64 self.nc
  let dyn47 := Dyn.mk _ core.fmt.DebugU64 self.lv
  let dyn48 := Dyn.mk _ core.fmt.DebugU64 self.dl
  let dyn49 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU64) self.counts
  let dyn50 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec
      params.Size.Insts.CoreFmtDebug)) self.sizes
  let values :=
    Array.to_slice
      (Array.make 51#usize [
        dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6, dyn7, dyn8, dyn9, dyn10,
        dyn11, dyn12, dyn13, dyn14, dyn15, dyn16, dyn17, dyn18, dyn19, dyn20,
        dyn21, dyn22, dyn23, dyn24, dyn25, dyn26, dyn27, dyn28, dyn29, dyn30,
        dyn31, dyn32, dyn33, dyn34, dyn35, dyn36, dyn37, dyn38, dyn39, dyn40,
        dyn41, dyn42, dyn43, dyn44, dyn45, dyn46, dyn47, dyn48, dyn49, dyn50
        ])
  let s ←
    lift (Array.to_slice
      (Array.make 51#usize [
        Rust.toStr "number", Rust.toStr "kind", Rust.toStr "set", Rust.toStr "t", Rust.toStr "n", Rust.toStr
        "h", Rust.toStr "b1", Rust.toStr "bw", Rust.toStr "ba", Rust.toStr "bb", Rust.toStr "l0", Rust.toStr
        "l", Rust.toStr "ratio", Rust.toStr "fine", Rust.toStr "m", Rust.toStr "hw", Rust.toStr "ha",
        Rust.toStr "hb", Rust.toStr "cw", Rust.toStr "ca", Rust.toStr "cb", Rust.toStr "d0", Rust.toStr
        "cap", Rust.toStr "s0", Rust.toStr "ng", Rust.toStr "nk", Rust.toStr "listed", Rust.toStr
        "peak", Rust.toStr "squares", Rust.toStr "k", Rust.toStr "price", Rust.toStr "ceiling",
        Rust.toStr "lm", Rust.toStr "x1", Rust.toStr "x2", Rust.toStr "p1", Rust.toStr "p2", Rust.toStr
        "gam", Rust.toStr "nb1", Rust.toStr "nb2", Rust.toStr "chi", Rust.toStr "a1", Rust.toStr "a2",
        Rust.toStr "nr", Rust.toStr "fm", Rust.toStr "fe", Rust.toStr "nc", Rust.toStr "lv", Rust.toStr "dl",
        Rust.toStr "counts", Rust.toStr "sizes"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Row") s values

/-- Trait implementation: [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Row}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Row.Insts.CoreFmtDebug : core.fmt.Debug params.Row := {
  fmt := params.Row.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::params::levels]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.levels_loop.body
  (all : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (counts : alloc.vec.Vec Std.U64) («open» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some z =>
    let counts1 ←
      if «open»
      then do
           let i ← Slice.index_usize all z
           alloc.vec.Vec.push counts i
      else ok counts
    if «open»
    then let i ← Slice.index_usize all z
         ok (cont (iter1, counts1, i != 0#u64))
    else ok (cont (iter1, counts1, false))

/-- [rime_earned::params::levels]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.levels_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64)
  (counts : alloc.vec.Vec Std.U64) («open» : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, counts1, open1) => params.levels_loop.body all iter1 counts1
      open1)
    (iter, counts, «open»)

/-- [rime_earned::params::levels]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.levels (all : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len all
  params.levels_loop { start := 0#usize, «end» := i } all (alloc.vec.Vec.new
    Std.U64) true

/-- [rime_earned::params::kind_of]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.kind_of (x : Std.U64) : Result params.Kind := do
  match x with
  | 1#uscalar => ok params.Kind.Fixed
  | 2#uscalar => ok params.Kind.Pieces
  | _ => ok params.Kind.Groups

/-- [rime_earned::params::build]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.build
  (v : Array Std.U64 49#usize) (counts : Slice Std.U64)
  (sizes : alloc.vec.Vec params.Size) :
  Result params.Row
  := do
  let i ← Array.index_usize v 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize v 1#usize
  let k ← params.kind_of i2
  let i3 ← Array.index_usize v 2#usize
  let s ←
    if i3 = 65#u64
    then ok mldsa.params.Set.MlDsa65
    else ok mldsa.params.Set.MlDsa87
  let i4 ← Array.index_usize v 3#usize
  let i5 ← lift (UScalar.cast .Usize i4)
  let i6 ← Array.index_usize v 4#usize
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← Array.index_usize v 5#usize
  let i9 ← lift (UScalar.cast .Usize i8)
  let i10 ← Array.index_usize v 6#usize
  let i11 ← Array.index_usize v 7#usize
  let i12 ← Array.index_usize v 8#usize
  let i13 ← Array.index_usize v 9#usize
  let i14 ← Array.index_usize v 10#usize
  let i15 ← lift (UScalar.cast .U32 i14)
  let i16 ← Array.index_usize v 11#usize
  let i17 ← lift (UScalar.cast .U32 i16)
  let i18 ← Array.index_usize v 12#usize
  let i19 ← lift (UScalar.cast .U32 i18)
  let i20 ← Array.index_usize v 13#usize
  let i21 ← lift (UScalar.cast .U32 i20)
  let i22 ← Array.index_usize v 14#usize
  let i23 ← lift (UScalar.cast .Usize i22)
  let i24 ← Array.index_usize v 15#usize
  let i25 ← lift (UScalar.cast .Usize i24)
  let i26 ← Array.index_usize v 16#usize
  let i27 ← lift (UScalar.cast .Usize i26)
  let i28 ← Array.index_usize v 17#usize
  let i29 ← lift (UScalar.cast .Usize i28)
  let i30 ← Array.index_usize v 18#usize
  let i31 ← Array.index_usize v 19#usize
  let i32 ← Array.index_usize v 20#usize
  let i33 ← Array.index_usize v 21#usize
  let i34 ← lift (UScalar.cast .U32 i33)
  let i35 ← Array.index_usize v 22#usize
  let i36 ← lift (UScalar.cast .U32 i35)
  let i37 ← Array.index_usize v 23#usize
  let i38 ← lift (UScalar.cast .U32 i37)
  let i39 ← Array.index_usize v 24#usize
  let i40 ← lift (UScalar.cast .Usize i39)
  let i41 ← Array.index_usize v 25#usize
  let i42 ← lift (UScalar.cast .Usize i41)
  let i43 ← Array.index_usize v 26#usize
  let i44 ← lift (UScalar.cast .Usize i43)
  let i45 ← Array.index_usize v 27#usize
  let i46 ← lift (UScalar.cast .U32 i45)
  let i47 ← Array.index_usize v 28#usize
  let i48 ← lift (UScalar.cast .U32 i47)
  let i49 ← Array.index_usize v 29#usize
  let i50 ← lift (UScalar.cast .Usize i49)
  let i51 ← Array.index_usize v 30#usize
  let i52 ← Array.index_usize v 31#usize
  let i53 ← Array.index_usize v 32#usize
  let i54 ← Array.index_usize v 33#usize
  let i55 ← Array.index_usize v 34#usize
  let i56 ← Array.index_usize v 35#usize
  let i57 ← Array.index_usize v 36#usize
  let i58 ← Array.index_usize v 37#usize
  let i59 ← Array.index_usize v 38#usize
  let i60 ← lift (UScalar.cast .U32 i59)
  let i61 ← Array.index_usize v 39#usize
  let i62 ← lift (UScalar.cast .U32 i61)
  let i63 ← Array.index_usize v 40#usize
  let i64 ← Array.index_usize v 41#usize
  let i65 ← Array.index_usize v 42#usize
  let i66 ← Array.index_usize v 43#usize
  let i67 ← Array.index_usize v 44#usize
  let i68 ← Array.index_usize v 45#usize
  let i69 ← lift (UScalar.cast .U32 i68)
  let i70 ← Array.index_usize v 46#usize
  let i71 ← Array.index_usize v 47#usize
  let i72 ← Array.index_usize v 48#usize
  let v1 ← params.levels counts
  ok
    {
      number := i1,
      kind := k,
      set := s,
      t := i5,
      n := i7,
      h := i9,
      b1 := i10,
      bw := i11,
      ba := i12,
      bb := i13,
      l0 := i15,
      l := i17,
      ratio := i19,
      fine := i21,
      m := i23,
      hw := i25,
      ha := i27,
      hb := i29,
      cw := i30,
      ca := i31,
      cb := i32,
      d0 := i34,
      cap := i36,
      s0 := i38,
      ng := i40,
      nk := i42,
      listed := i44,
      peak := i46,
      squares := i48,
      k := i50,
      price := i51,
      ceiling := i52,
      lm := i53,
      x1 := i54,
      x2 := i55,
      p1 := i56,
      p2 := i57,
      gam := i58,
      nb1 := i60,
      nb2 := i62,
      chi := i63,
      a1 := i64,
      a2 := i65,
      nr := i66,
      fm := i67,
      fe := i69,
      nc := i70,
      lv := i71,
      dl := i72,
      counts := v1,
      sizes
    }

/-- [rime_earned::params::put]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.put_loop.body
  (v : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize v a
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::params::put]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.put_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => params.put_loop.body v iter1 out1)
    (iter, out)

/-- [rime_earned::params::put]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.put
  (out : alloc.vec.Vec Std.U8) (v : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len v
  params.put_loop { start := 0#usize, «end» := i } out v

/-- [rime_earned::params::put_size]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.put_size_loop.body
  (v : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v a
    let i1 ← lift (IScalar.hcast .U64 i)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let out1 ← params.put out s
    ok (cont (iter1, out1))

/-- [rime_earned::params::put_size]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.put_size_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => params.put_size_loop.body v iter1 out1)
    (iter, out)

/-- [rime_earned::params::put_size]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.put_size
  (out : alloc.vec.Vec Std.U8) (s : params.Size) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U64 s.k)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, s.v ]))
  let out1 ← params.put out s1
  let i1 := alloc.vec.Vec.len s.w
  params.put_size_loop { start := 0#usize, «end» := i1 } out1 s.w

/-- [rime_earned::params::gcd]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.gcd (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  if b = 0#u64
  then ok a
  else let i ← a % b
       params.gcd b i
partial_fixpoint

/-- [rime_earned::params::lcm]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.lcm_loop.body
  (iter : core.ops.range.Range Std.U64) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← params.gcd out a
    let i1 ← out / i
    let out1 ← i1 * a
    ok (cont (iter1, out1))

/-- [rime_earned::params::lcm]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.lcm_loop
  (iter : core.ops.range.Range Std.U64) (out : Std.U64) : Result Std.U64 := do
  loop
    (fun (iter1, out1) => params.lcm_loop.body iter1 out1)
    (iter, out)

/-- [rime_earned::params::lcm]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.lcm (n : Std.Usize) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 n)
  let i1 ← i + 1#u64
  params.lcm_loop { start := 1#u64, «end» := i1 } 1#u64

/-- [rime_earned::params::{rime_earned::params::Row}::number]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.impl.number (self : params.Row) : Result Std.U8 := do
  ok self.number

/-- [rime_earned::params::{rime_earned::params::Row}::kind]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.impl.kind (self : params.Row) : Result params.Kind := do
  ok self.kind

/-- [rime_earned::params::{rime_earned::params::Row}::format]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.format (self : params.Row) : Result mldsa.params.Set := do
  ok self.set

/-- [rime_earned::params::{rime_earned::params::Row}::parties]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.parties (self : params.Row) : Result Std.Usize := do
  ok self.n

/-- [rime_earned::params::{rime_earned::params::Row}::threshold]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.threshold (self : params.Row) : Result Std.Usize := do
  ok self.t

/-- [rime_earned::params::{rime_earned::params::Row}::attempts]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.attempts (self : params.Row) : Result Std.Usize := do
  ok self.k

/-- [rime_earned::params::{rime_earned::params::Row}::price]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.impl.price (self : params.Row) : Result Std.U64 := do
  ok self.price

/-- [rime_earned::params::{rime_earned::params::Row}::ceiling]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.impl.ceiling (self : params.Row) : Result Std.U64 := do
  ok self.ceiling

/-- [rime_earned::params::{rime_earned::params::Row}::samples]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.samples (self : params.Row) : Result Std.U64 := do
  ok self.nc

/-- [rime_earned::params::{rime_earned::params::Row}::first_party]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.first_party (self : params.Row) : Result Std.U16 := do
  let b ←
    params.Kind.Insts.CoreCmpPartialEqKind.eq self.kind params.Kind.Groups
  if b
  then ok 0#u16
  else ok 1#u16

/-- [rime_earned::params::{rime_earned::params::Row}::everyone]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.everyone (self : params.Row) : Result Std.U64 := do
  let i ← 1#u64 <<< self.n
  i - 1#u64

/-- [rime_earned::params::{rime_earned::params::Row}::both]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.both (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.l1 self
  let i1 ← params.Row.k2 self
  i + i1

/-- [rime_earned::params::{rime_earned::params::Row}::terms]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.terms (self : params.Row) : Result Std.Usize := do
  let p ← mldsa.params.Set.params self.set
  p.tau - 1#usize

/-- [rime_earned::params::{rime_earned::params::Row}::tilde]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.tilde (self : params.Row) : Result Std.Usize := do
  let p ← mldsa.params.Set.params self.set
  ok p.hash

/-- [rime_earned::params::{rime_earned::params::Row}::set_len]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.set_len (self : params.Row) : Result Std.Usize := do
  let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq self.kind params.Kind.Fixed
  if b
  then ok 0#usize
  else ok 8#usize

/-- [rime_earned::params::{rime_earned::params::Row}::tag_len]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.tag_len (self : params.Row) : Result Std.Usize := do
  let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq self.kind params.Kind.Fixed
  if b
  then ok 0#usize
  else ok 32#usize

/-- [rime_earned::params::{rime_earned::params::Row}::holders]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.holders (self : params.Row) : Result Std.Usize := do
  let i ← self.n - self.t
  i + 1#usize

/-- [rime_earned::params::{rime_earned::params::Row}::odd]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.odd (self : params.Row) : Result Std.U64 := do
  let i ← params.Row.holders self
  let i1 ← if self.t < i
           then ok self.t
           else params.Row.holders self
  let whole ← params.lcm i1
  let i2 ← core.num.U64.trailing_zeros whole
  whole >>> i2

/-- [rime_earned::params::{rime_earned::params::Row}::den]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.den (self : params.Row) : Result Std.U64 := do
  match self.kind with
  | params.Kind.Fixed => ok 1#u64
  | params.Kind.Pieces => let i ← params.Row.odd self
                          i <<< 12#i32
  | params.Kind.Groups => let i ← params.Row.holders self
                          params.lcm i

/-- [rime_earned::params::{rime_earned::params::Row}::weight]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.Row.weight_loop.body
  (v : alloc.vec.Vec params.Size) (k : Std.Usize) (inside : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size) v
        a
    if s.k = k
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size)
          v a
      let i ← inside - 1#usize
      let found1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          s1.w i
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [rime_earned::params::{rime_earned::params::Row}::weight]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.Row.weight_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec params.Size)
  (k : Std.Usize) (inside : Std.Usize) (found : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, found1) => params.Row.weight_loop.body v k inside iter1
      found1)
    (iter, found)

/-- [rime_earned::params::{rime_earned::params::Row}::weight]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.weight
  (self : params.Row) (k : Std.Usize) (inside : Std.Usize) :
  Result Std.I64
  := do
  let i := alloc.vec.Vec.len self.sizes
  params.Row.weight_loop { start := 0#usize, «end» := i } self.sizes k inside
    0#i64

/-- [rime_earned::params::{rime_earned::params::Row}::put_sizes]: loop body 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_earned.params.Row.put_sizes_loop.body
  (v : alloc.vec.Vec params.Size) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size) v
        a
    let out1 ← params.put_size out s
    ok (cont (iter1, out1))

/-- [rime_earned::params::{rime_earned::params::Row}::put_sizes]: loop 0:
    Source: 'rime-earned/src/params.rs' -/
@[rust_loop]
def _root_.rime_earned.params.Row.put_sizes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec params.Size)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => params.Row.put_sizes_loop.body v iter1 out1)
    (iter, out)

/-- [rime_earned::params::{rime_earned::params::Row}::put_sizes]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.put_sizes
  (self : params.Row) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.sizes
  params.Row.put_sizes_loop { start := 0#usize, «end» := i } self.sizes out

/-- [rime_earned::params::{rime_earned::params::Row}::record]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.record (self : params.Row) : Result (alloc.vec.Vec Std.U8) := do
  let (s, format) ←
    match self.set with
    | mldsa.params.Set.MlDsa44 => ok (mldsa.params.Set.MlDsa44, 44#u64)
    | mldsa.params.Set.MlDsa65 => ok (mldsa.params.Set.MlDsa65, 65#u64)
    | mldsa.params.Set.MlDsa87 => ok (mldsa.params.Set.MlDsa87, 87#u64)
  let i ← lift (core.convert.num.FromU64U8.from self.number)
  let i1 := read_discriminant self.kind
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← i2 + 1#u64
  let i4 ← lift (UScalar.cast .U64 self.t)
  let i5 ← lift (UScalar.cast .U64 self.n)
  let s1 ← lift (Array.to_slice (Array.make 5#usize [ i, i3, format, i4, i5 ]))
  let x ← params.put (alloc.vec.Vec.new Std.U8) s1
  let i6 ← lift (UScalar.cast .U64 self.h)
  let i7 ← lift (core.convert.num.FromU64U32.from self.l0)
  let i8 ← lift (core.convert.num.FromU64U32.from self.l)
  let s2 ←
    lift (Array.to_slice
      (Array.make 7#usize [ i6, self.b1, self.bw, self.ba, self.bb, i7, i8 ]))
  let x1 ← params.put x s2
  let i9 ← lift (core.convert.num.FromU64U32.from self.ratio)
  let i10 ← lift (core.convert.num.FromU64U32.from self.fine)
  let i11 ← lift (UScalar.cast .U64 self.m)
  let i12 ← lift (UScalar.cast .U64 self.hw)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ i9, i10, i11, i12 ]))
  let x2 ← params.put x1 s3
  let i13 ← lift (UScalar.cast .U64 self.ha)
  let i14 ← lift (UScalar.cast .U64 self.hb)
  let i15 ← lift (core.convert.num.FromU64U32.from self.d0)
  let s4 ←
    lift (Array.to_slice
      (Array.make 6#usize [ i13, i14, self.cw, self.ca, self.cb, i15 ]))
  let x3 ← params.put x2 s4
  let i16 ← lift (core.convert.num.FromU64U32.from self.cap)
  let i17 ← lift (core.convert.num.FromU64U32.from self.s0)
  let i18 ← lift (UScalar.cast .U64 self.ng)
  let i19 ← lift (UScalar.cast .U64 self.nk)
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ i16, i17, i18, i19 ]))
  let x4 ← params.put x3 s5
  let i20 ← lift (UScalar.cast .U64 self.listed)
  let i21 ← lift (core.convert.num.FromU64U32.from self.peak)
  let i22 ← lift (core.convert.num.FromU64U32.from self.squares)
  let i23 ← lift (UScalar.cast .U64 self.k)
  let s6 ← lift (Array.to_slice (Array.make 4#usize [ i20, i21, i22, i23 ]))
  let x5 ← params.put x4 s6
  let s7 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        self.price, self.ceiling, self.lm, self.x1, self.x2, self.p1, 
        self.p2, self.gam
        ]))
  let x6 ← params.put x5 s7
  let i24 ← lift (core.convert.num.FromU64U32.from self.nb1)
  let i25 ← lift (core.convert.num.FromU64U32.from self.nb2)
  let s8 ←
    lift (Array.to_slice
      (Array.make 6#usize [ i24, i25, self.chi, self.a1, self.a2, self.nr ]))
  let x7 ← params.put x6 s8
  let i26 ← lift (core.convert.num.FromU64U32.from self.fe)
  let s9 ←
    lift (Array.to_slice
      (Array.make 5#usize [ self.fm, i26, self.nc, self.lv, self.dl ]))
  let x8 ← params.put x7 s9
  let i27 := alloc.vec.Vec.len self.counts
  let i28 ← lift (UScalar.cast .U64 i27)
  let s10 ← lift (Array.to_slice (Array.make 1#usize [ i28 ]))
  let x9 ← params.put x8 s10
  let s11 := alloc.vec.Vec.deref self.counts
  let x10 ← params.put x9 s11
  params.Row.put_sizes { self with set := s } x10

/-- [rime_earned::params::{rime_earned::params::Row}::digest]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.digest
  (self : params.Row) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 114#u8, 111#u8, 119#u8 ]))
  let f ← frame.h s
  let v ← params.Row.record self
  let s1 := alloc.vec.Vec.deref v
  let f1 ← frame.Framed.part f s1
  frame.Framed.public 64#usize f1

/-- [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Places}::clone]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.Insts.CoreCloneClone.clone
  (self : params.Places) : Result params.Places := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.m)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.at
  ok { m := i, «at» := v }

/-- Trait implementation: [rime_earned::params::{impl core::clone::Clone for rime_earned::params::Places}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Places.Insts.CoreCloneClone : core.clone.Clone params.Places := {
  clone := params.Places.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::params::{impl core::marker::StructuralPartialEq for rime_earned::params::Places}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Places.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Places := {
}

/-- [rime_earned::params::{impl core::cmp::PartialEq<rime_earned::params::Places> for rime_earned::params::Places}::eq]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.Insts.CoreCmpPartialEqPlaces.eq
  (self : params.Places) (other : params.Places) : Result Bool := do
  if self.m = other.m
  then
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.at other.at
  else ok false

/-- Trait implementation: [rime_earned::params::{impl core::cmp::PartialEq<rime_earned::params::Places> for rime_earned::params::Places}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
impl_def params.Places.Insts.CoreCmpPartialEqPlaces : core.cmp.PartialEq
  params.Places params.Places := {
  eq := params.Places.Insts.CoreCmpPartialEqPlaces.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Places.Insts.CoreCmpPartialEqPlaces
}

/-- [rime_earned::params::{impl core::cmp::Eq for rime_earned::params::Places}::assert_fields_are_eq]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Places) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::params::{impl core::cmp::Eq for rime_earned::params::Places}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Places.Insts.CoreCmpEq : core.cmp.Eq params.Places := {
  partialEqInst := params.Places.Insts.CoreCmpPartialEqPlaces
  assert_fields_are_eq := params.Places.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Places}::fmt]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.Insts.CoreFmtDebug.fmt
  (self : params.Places) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.m
  let dyn1 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.at
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "Places") (Rust.toStr "m")
    dyn (Rust.toStr "at") dyn1

/-- Trait implementation: [rime_earned::params::{impl core::fmt::Debug for rime_earned::params::Places}]
    Source: 'rime-earned/src/params.rs' -/
@[reducible]
def _root_.rime_earned.params.Places.Insts.CoreFmtDebug : core.fmt.Debug params.Places := {
  fmt := params.Places.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::params::{rime_earned::params::Places}::place]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Places.place
  (self : params.Places) (x : Std.Usize) : Result Std.Usize := do
  let i ← params.Places.row self x
  let i1 ← 256#usize * i
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) 
      self.at x
  let i3 ← lift (core.convert.num.FromUsizeU8.from i2)
  i1 + i3

end rime_earned
