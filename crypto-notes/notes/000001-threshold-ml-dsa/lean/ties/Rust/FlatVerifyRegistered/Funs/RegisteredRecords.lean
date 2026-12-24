-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::records::QUOTIENT_BITS]
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.records.QUOTIENT_BITS : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 35#usize, 26#usize ]

/-- [aggregate_flat_verify_registered::registered::records::QUOTIENTS_AT]
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.records.QUOTIENTS_AT : Std.Usize := 448#usize

/-- [aggregate_flat_verify_registered::registered::records::quotient]:
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
def _root_.aggregate_flat_verify_registered.registered.records.quotient
  (t : Std.Usize) : Result registered.records.Field := do
  let over_f ← Array.index_usize registered.records.QUOTIENT_BITS 0#usize
  let over_fp ← Array.index_usize registered.records.QUOTIENT_BITS 1#usize
  if t < fq.DEGREE
  then
    let i ← over_f * t
    let i1 ← registered.records.QUOTIENTS_AT + i
    ok { «at» := i1, bits := over_f }
  else
    let i ← over_f * fq.DEGREE
    let i1 ← registered.records.QUOTIENTS_AT + i
    let i2 ← t - fq.DEGREE
    let i3 ← over_fp * i2
    let i4 ← i1 + i3
    ok { «at» := i4, bits := over_fp }

/-- [aggregate_flat_verify_registered::registered::records::remainder]:
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
def _root_.aggregate_flat_verify_registered.registered.records.remainder
  (t : Std.Usize) : Result registered.records.Field := do
  if t < fq.DEGREE
  then
    let i ← registered.RING_BITS * t
    ok { «at» := i, bits := registered.RING_BITS }
  else
    let i ← registered.RING_BITS * fq.DEGREE
    let i1 ← t - fq.DEGREE
    let i2 ← registered.DIGEST_BITS
    let i3 ← i2 * i1
    let i4 ← i + i3
    let i5 ← registered.DIGEST_BITS
    ok { «at» := i4, bits := i5 }

/-- [aggregate_flat_verify_registered::registered::records::modulus]:
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
def _root_.aggregate_flat_verify_registered.registered.records.modulus (t : Std.Usize) : Result Std.U64 := do
  if t < fq.DEGREE
  then ok (UScalar.cast .U64 fq.Q)
  else fp.P

/-- [aggregate_flat_verify_registered::registered::records::WORDS]
    Source: 'aggregate/flat-verify/src/registered/records.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.records.WORDS : Std.Usize := 16#usize

end aggregate_flat_verify_registered
