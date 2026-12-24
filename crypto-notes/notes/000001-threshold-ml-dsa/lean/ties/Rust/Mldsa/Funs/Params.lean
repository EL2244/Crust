-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::params::{mldsa::params::Set}::params]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.params (self : params.Set) : Result params.Params := do
  match self with
  | params.Set.MlDsa44 =>
    ok
      {
        k := 4#usize,
        l := 4#usize,
        eta := 2#u32,
        tau := 39#usize,
        beta := 78#u32,
        gamma1 := 131072#u32,
        gamma2 := 95232#u32,
        omega := 80#usize,
        hash := 32#usize,
        eta_bits := 3#u32,
        z_bits := 18#u32,
        w_bits := 6#u32,
        cells := 44#u32,
        cell_inverse := 92364889#u64
      }
  | params.Set.MlDsa65 =>
    ok
      {
        k := 6#usize,
        l := 5#usize,
        eta := 4#u32,
        tau := 49#usize,
        beta := 196#u32,
        gamma1 := 524288#u32,
        gamma2 := 261888#u32,
        omega := 55#usize,
        hash := 48#usize,
        eta_bits := 4#u32,
        z_bits := 20#u32,
        w_bits := 4#u32,
        cells := 16#u32,
        cell_inverse := 33587233#u64
      }
  | params.Set.MlDsa87 =>
    ok
      {
        k := 8#usize,
        l := 7#usize,
        eta := 2#u32,
        tau := 60#usize,
        beta := 120#u32,
        gamma1 := 524288#u32,
        gamma2 := 261888#u32,
        omega := 75#usize,
        hash := 64#usize,
        eta_bits := 3#u32,
        z_bits := 20#u32,
        w_bits := 4#u32,
        cells := 16#u32,
        cell_inverse := 33587233#u64
      }

/-- [mldsa::params::{mldsa::params::Set}::sig_len]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.sig_len (self : params.Set) : Result Std.Usize := do
  let p ← params.Set.params self
  let i ← lift (UScalar.cast .Usize p.z_bits)
  let i1 ← 32#usize * i
  let i2 ← i1 * p.l
  let i3 ← p.hash + i2
  let i4 ← i3 + p.omega
  i4 + p.k

/-- [mldsa::params::MAX_K]
    Source: 'common/mldsa/src/params.rs' -/
@[global_simps, irreducible] def _root_.mldsa.params.MAX_K : Std.Usize := 8#usize

/-- [mldsa::params::MAX_L]
    Source: 'common/mldsa/src/params.rs' -/
@[global_simps, irreducible] def _root_.mldsa.params.MAX_L : Std.Usize := 7#usize

/-- [mldsa::params::{impl core::clone::Clone for mldsa::params::Set}::clone]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.Insts.CoreCloneClone.clone
  (self : params.Set) : Result params.Set := do
  ok self

/-- Trait implementation: [mldsa::params::{impl core::clone::Clone for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreCloneClone : core.clone.Clone params.Set := {
  clone := params.Set.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [mldsa::params::{impl core::marker::Copy for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreMarkerCopy : core.marker.Copy params.Set := {
  cloneInst := params.Set.Insts.CoreCloneClone
}

/-- [mldsa::params::{impl core::fmt::Debug for mldsa::params::Set}::fmt]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.Insts.CoreFmtDebug.fmt
  (self : params.Set) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | params.Set.MlDsa44 => core.fmt.Formatter.write_str f (Rust.toStr "MlDsa44")
  | params.Set.MlDsa65 => core.fmt.Formatter.write_str f (Rust.toStr "MlDsa65")
  | params.Set.MlDsa87 => core.fmt.Formatter.write_str f (Rust.toStr "MlDsa87")

/-- Trait implementation: [mldsa::params::{impl core::fmt::Debug for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreFmtDebug : core.fmt.Debug params.Set := {
  fmt := params.Set.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [mldsa::params::{impl core::marker::StructuralPartialEq for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Set := {
}

/-- [mldsa::params::{impl core::cmp::PartialEq<mldsa::params::Set> for mldsa::params::Set}::eq]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq
  (self : params.Set) (other : params.Set) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [mldsa::params::{impl core::cmp::PartialEq<mldsa::params::Set> for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreCmpPartialEqSet : core.cmp.PartialEq params.Set
  params.Set := {
  eq := params.Set.Insts.CoreCmpPartialEqSet.eq
}

/-- [mldsa::params::{impl core::cmp::Eq for mldsa::params::Set}::assert_fields_are_eq]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Set) : Result Unit := do
  ok ()

/-- Trait implementation: [mldsa::params::{impl core::cmp::Eq for mldsa::params::Set}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Set.Insts.CoreCmpEq : core.cmp.Eq params.Set := {
  partialEqInst := params.Set.Insts.CoreCmpPartialEqSet
  assert_fields_are_eq := params.Set.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [mldsa::params::{impl core::clone::Clone for mldsa::params::Params}::clone]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Params.Insts.CoreCloneClone.clone
  (self : params.Params) : Result params.Params := do
  ok self

/-- Trait implementation: [mldsa::params::{impl core::clone::Clone for mldsa::params::Params}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Params.Insts.CoreCloneClone : core.clone.Clone params.Params := {
  clone := params.Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [mldsa::params::{impl core::marker::Copy for mldsa::params::Params}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Params.Insts.CoreMarkerCopy : core.marker.Copy params.Params := {
  cloneInst := params.Params.Insts.CoreCloneClone
}

/-- [mldsa::params::{impl core::fmt::Debug for mldsa::params::Params}::fmt]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Params.Insts.CoreFmtDebug.fmt
  (self : params.Params) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.k
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.l
  let dyn2 := Dyn.mk _ core.fmt.DebugU32 self.eta
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.tau
  let dyn4 := Dyn.mk _ core.fmt.DebugU32 self.beta
  let dyn5 := Dyn.mk _ core.fmt.DebugU32 self.gamma1
  let dyn6 := Dyn.mk _ core.fmt.DebugU32 self.gamma2
  let dyn7 := Dyn.mk _ core.fmt.DebugUsize self.omega
  let dyn8 := Dyn.mk _ core.fmt.DebugUsize self.hash
  let dyn9 := Dyn.mk _ core.fmt.DebugU32 self.eta_bits
  let dyn10 := Dyn.mk _ core.fmt.DebugU32 self.z_bits
  let dyn11 := Dyn.mk _ core.fmt.DebugU32 self.w_bits
  let dyn12 := Dyn.mk _ core.fmt.DebugU32 self.cells
  let dyn13 :=
    Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU64) self.cell_inverse
  let values :=
    Array.to_slice
      (Array.make 14#usize [
        dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6, dyn7, dyn8, dyn9, dyn10,
        dyn11, dyn12, dyn13
        ])
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        Rust.toStr "k", Rust.toStr "l", Rust.toStr "eta", Rust.toStr "tau", Rust.toStr "beta", Rust.toStr
        "gamma1", Rust.toStr "gamma2", Rust.toStr "omega", Rust.toStr "hash", Rust.toStr
        "eta_bits", Rust.toStr "z_bits", Rust.toStr "w_bits", Rust.toStr "cells", Rust.toStr
        "cell_inverse"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Params") s values

/-- Trait implementation: [mldsa::params::{impl core::fmt::Debug for mldsa::params::Params}]
    Source: 'common/mldsa/src/params.rs' -/
@[reducible]
def _root_.mldsa.params.Params.Insts.CoreFmtDebug : core.fmt.Debug params.Params := {
  fmt := params.Params.Insts.CoreFmtDebug.fmt
}

/-- [mldsa::params::{mldsa::params::Set}::pk_len]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.pk_len (self : params.Set) : Result Std.Usize := do
  let p ← params.Set.params self
  let i ← 320#usize * p.k
  32#usize + i

/-- [mldsa::params::{mldsa::params::Set}::sk_len]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.sk_len (self : params.Set) : Result Std.Usize := do
  let p ← params.Set.params self
  let i ← lift (UScalar.cast .Usize p.eta_bits)
  let i1 ← 32#usize * i
  let i2 ← p.l + p.k
  let i3 ← i1 * i2
  let i4 ← 128#usize + i3
  let i5 ← 416#usize * p.k
  i4 + i5

/-- [mldsa::params::{mldsa::params::Set}::w1_len]:
    Source: 'common/mldsa/src/params.rs' -/
def _root_.mldsa.params.Set.w1_len (self : params.Set) : Result Std.Usize := do
  let p ← params.Set.params self
  let i ← lift (UScalar.cast .Usize p.w_bits)
  let i1 ← 32#usize * i
  i1 * p.k

end mldsa
