-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Field
import Rust.GyreHelpedBatch.Funs.Shows
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::circuit::XI_CANDIDATES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.XI_CANDIDATES : Result Std.Usize := key.N1 + 12#usize

/-- [gyre_helped::circuit::R_CANDIDATES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.R_CANDIDATES : Result Std.Usize := key.N2 + 14#usize

/-- [gyre_helped::circuit::CANDIDATES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.CANDIDATES : Result Std.Usize := do
  let i ← circuit.XI_CANDIDATES
  let i1 ← circuit.R_CANDIDATES
  i + i1

/-- [gyre_helped::circuit::WIDTH]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.WIDTH : Std.Usize := 23#usize

/-- [gyre_helped::circuit::M_BITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.M_BITS : Result Std.Usize := do
  let i ← circuit.CANDIDATES
  circuit.WIDTH * i

/-- [gyre_helped::circuit::U_BITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.U_BITS : Result Std.Usize := do
  let i ← 6#usize * key.N1
  let i1 ← circuit.M_BITS
  i1 + i

/-- [gyre_helped::circuit::P_BITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.P_BITS : Result Std.Usize := do
  let i ← 4#usize * key.N2
  let i1 ← circuit.U_BITS
  i1 + i

/-- [gyre_helped::circuit::TEST_BITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.TEST_BITS : Result Std.Usize := do
  let i ← circuit.P_BITS
  i + key.N2

/-- [gyre_helped::circuit::BITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.BITS : Result Std.Usize := do
  let i ← 3#usize * key.N2
  let i1 ← circuit.TEST_BITS
  i1 + i

/-- [gyre_helped::circuit::TRITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.TRITS : Result Std.Usize := do
  let i ← 2#usize * key.N1
  let i1 ← 2#usize * key.N2
  i + i1

/-- [gyre_helped::circuit::TESTS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.TESTS : Result Std.Usize := 3#usize * key.N2

/-- [gyre_helped::circuit::Y0]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.Y0 : Std.U32 := 523776#u32

/-- [gyre_helped::circuit::GAMMA2]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.GAMMA2 : Std.U32 := 261888#u32

/-- [gyre_helped::circuit::LOW_BASE]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.LOW_BASE : Std.U32 := 296#u32

/-- [gyre_helped::circuit::HIGH_BASE]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.HIGH_BASE : Std.U32 := 941781#u32

/-- [gyre_helped::circuit::BORROW]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.BORROW : Array Std.U32 3#usize :=
  Array.make 3#usize [ 48132#u32, 6846142#u32, 3222806#u32 ]

/-- [gyre_helped::circuit::ROW_63]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_63 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 30#u32, 6038#u32 ]

/-- [gyre_helped::circuit::ROW_62]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_62 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 2#u32, 637#u32 ]

/-- [gyre_helped::circuit::ROW_61]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_61 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 10016#u32, 6321033#u32
    ]

/-- [gyre_helped::circuit::ROW_60]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_60 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 636#u32, 1007530#u32
    ]

/-- [gyre_helped::circuit::ROW_59]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_59 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 10016#u32, 4328969#u32
    ]

/-- [gyre_helped::circuit::ROW_58]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_58 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 203514#u32, 5965336#u32
    ]

/-- [gyre_helped::circuit::ROW_57]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_57 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 31003#u32, 7807543#u32
    ]

/-- [gyre_helped::circuit::ROW_56]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_56 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 636#u32, 43934#u32
    ]

/-- [gyre_helped::circuit::ROW_55]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_55 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 636#u32, 161278#u32
    ]

/-- [gyre_helped::circuit::ROW_54]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_54 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 44766#u32, 1825912#u32
    ]

/-- [gyre_helped::circuit::ROW_53]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_53 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 157892#u32, 5481005#u32
    ]

/-- [gyre_helped::circuit::ROW_52]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_52 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 15023#u32, 1594886#u32
    ]

/-- [gyre_helped::circuit::ROW_51]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_51 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 636#u32, 227566#u32
    ]

/-- [gyre_helped::circuit::ROW_50]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_50 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 10016#u32, 413710#u32
    ]

/-- [gyre_helped::circuit::ROW_49]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_49 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 636#u32, 227567#u32
    ]

/-- [gyre_helped::circuit::ROW_48]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_48 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 30#u32, 1241#u32 ]

/-- [gyre_helped::circuit::ROW_47]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_47 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 30#u32, 1242#u32 ]

/-- [gyre_helped::circuit::ROW_46]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_46 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 636#u32, 92415#u32
    ]

/-- [gyre_helped::circuit::ROW_45]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_45 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 10016#u32, 2015230#u32
    ]

/-- [gyre_helped::circuit::ROW_44]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_44 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 636#u32, 2947994#u32
    ]

/-- [gyre_helped::circuit::ROW_43]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_43 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 14750#u32, 3011177#u32
    ]

/-- [gyre_helped::circuit::ROW_42]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_42 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 95901#u32, 7190490#u32
    ]

/-- [gyre_helped::circuit::ROW_41]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_41 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 31003#u32, 3083543#u32
    ]

/-- [gyre_helped::circuit::ROW_40]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_40 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 636#u32, 670002#u32
    ]

/-- [gyre_helped::circuit::ROW_39]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_39 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 636#u32, 58943#u32
    ]

/-- [gyre_helped::circuit::ROW_38]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_38 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 31003#u32, 4323472#u32
    ]

/-- [gyre_helped::circuit::ROW_37]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_37 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 41550#u32, 1301968#u32
    ]

/-- [gyre_helped::circuit::ROW_36]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_36 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 14750#u32, 7649388#u32
    ]

/-- [gyre_helped::circuit::ROW_35]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_35 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 636#u32, 972750#u32
    ]

/-- [gyre_helped::circuit::ROW_34]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_34 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 10016#u32, 6684438#u32
    ]

/-- [gyre_helped::circuit::ROW_33]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_33 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 2#u32, 1344#u32 ]

/-- [gyre_helped::circuit::ROW_32]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_32 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 30#u32, 2338#u32 ]

/-- [gyre_helped::circuit::ROW_31]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_31 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 8380323#u32, 4326#u32
    ]

/-- [gyre_helped::circuit::ROW_30]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_30 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 8379416#u32, 104646#u32
    ]

/-- [gyre_helped::circuit::ROW_29]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_29 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 638#u32, 520207#u32
    ]

/-- [gyre_helped::circuit::ROW_28]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_28 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 8379416#u32, 1581087#u32
    ]

/-- [gyre_helped::circuit::ROW_27]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_27 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 8379416#u32, 2079262#u32
    ]

/-- [gyre_helped::circuit::ROW_26]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_26 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 8371565#u32, 1379227#u32
    ]

/-- [gyre_helped::circuit::ROW_25]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_25 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 18922#u32, 2627046#u32
    ]

/-- [gyre_helped::circuit::ROW_24]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_24 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 8379418#u32, 53110#u32
    ]

/-- [gyre_helped::circuit::ROW_23]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_23 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 1463#u32, 8379185#u32, 9787#u32
    ]

/-- [gyre_helped::circuit::ROW_22]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_22 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 1463#u32, 34127#u32, 2546529#u32
    ]

/-- [gyre_helped::circuit::ROW_21]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_21 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 34050#u32, 1540#u32, 4088076#u32
    ]

/-- [gyre_helped::circuit::ROW_20]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_20 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 1463#u32, 8379457#u32, 70229#u32
    ]

/-- [gyre_helped::circuit::ROW_19]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_19 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 1463#u32, 8379458#u32, 70229#u32
    ]

/-- [gyre_helped::circuit::ROW_18]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_18 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 1463#u32, 1789#u32, 1098713#u32
    ]

/-- [gyre_helped::circuit::ROW_17]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_17 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 1463#u32, 8379459#u32, 70229#u32
    ]

/-- [gyre_helped::circuit::ROW_16]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_16 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 133#u32, 13#u32, 167#u32 ]

/-- [gyre_helped::circuit::ROW_15]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_15 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 39#u32, 108#u32, 2668#u32 ]

/-- [gyre_helped::circuit::ROW_14]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_14 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 462#u32, 8380251#u32, 1256583#u32
    ]

/-- [gyre_helped::circuit::ROW_13]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_13 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 2101#u32, 708#u32, 892365#u32
    ]

/-- [gyre_helped::circuit::ROW_12]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_12 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 462#u32, 8380251#u32, 3350168#u32
    ]

/-- [gyre_helped::circuit::ROW_11]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_11 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 462#u32, 2350#u32, 846025#u32
    ]

/-- [gyre_helped::circuit::ROW_10]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_10 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 9103#u32, 8380232#u32, 98043#u32
    ]

/-- [gyre_helped::circuit::ROW_9]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_9 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 500#u32, 8418#u32, 1368656#u32
    ]

/-- [gyre_helped::circuit::ROW_8]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_8 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 464#u32, 8380249#u32, 2011769#u32
    ]

/-- [gyre_helped::circuit::ROW_7]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_7 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 1#u32, 4#u32, 231#u32, 65#u32, 335750#u32
    ]

/-- [gyre_helped::circuit::ROW_6]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_6 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 5#u32, 502#u32, 8416#u32, 1368654#u32
    ]

/-- [gyre_helped::circuit::ROW_5]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_5 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 5#u32, 7781#u32, 69645#u32, 4015857#u32
    ]

/-- [gyre_helped::circuit::ROW_4]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_4 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 4#u32, 503#u32, 2307#u32, 1096826#u32
    ]

/-- [gyre_helped::circuit::ROW_3]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_3 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 1#u32, 3#u32, 3#u32, 504#u32, 8380209#u32, 429249#u32
    ]

/-- [gyre_helped::circuit::ROW_2]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_2 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 3#u32, 3#u32, 3252#u32, 8379974#u32, 1653460#u32
    ]

/-- [gyre_helped::circuit::ROW_1]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_1 : Array Std.U32 7#usize :=
  Array.make 7#usize [
    1#u32, 2#u32, 2#u32, 2#u32, 505#u32, 8380208#u32, 172946#u32
    ]

/-- [gyre_helped::circuit::ROW_0]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.ROW_0 : Array Std.U32 7#usize :=
  Array.make 7#usize [ 1#u32, 1#u32, 1#u32, 1#u32, 146#u32, 1#u32, 150#u32 ]

/-- [gyre_helped::circuit::TABLE]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.TABLE : Array (Array Std.U32 7#usize) 64#usize :=
  Array.make 64#usize [
    circuit.ROW_0, circuit.ROW_1, circuit.ROW_2, circuit.ROW_3, circuit.ROW_4,
    circuit.ROW_5, circuit.ROW_6, circuit.ROW_7, circuit.ROW_8, circuit.ROW_9,
    circuit.ROW_10, circuit.ROW_11, circuit.ROW_12, circuit.ROW_13,
    circuit.ROW_14, circuit.ROW_15, circuit.ROW_16, circuit.ROW_17,
    circuit.ROW_18, circuit.ROW_19, circuit.ROW_20, circuit.ROW_21,
    circuit.ROW_22, circuit.ROW_23, circuit.ROW_24, circuit.ROW_25,
    circuit.ROW_26, circuit.ROW_27, circuit.ROW_28, circuit.ROW_29,
    circuit.ROW_30, circuit.ROW_31, circuit.ROW_32, circuit.ROW_33,
    circuit.ROW_34, circuit.ROW_35, circuit.ROW_36, circuit.ROW_37,
    circuit.ROW_38, circuit.ROW_39, circuit.ROW_40, circuit.ROW_41,
    circuit.ROW_42, circuit.ROW_43, circuit.ROW_44, circuit.ROW_45,
    circuit.ROW_46, circuit.ROW_47, circuit.ROW_48, circuit.ROW_49,
    circuit.ROW_50, circuit.ROW_51, circuit.ROW_52, circuit.ROW_53,
    circuit.ROW_54, circuit.ROW_55, circuit.ROW_56, circuit.ROW_57,
    circuit.ROW_58, circuit.ROW_59, circuit.ROW_60, circuit.ROW_61,
    circuit.ROW_62, circuit.ROW_63
    ]

/-- [gyre_helped::circuit::COLUMN]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.circuit.COLUMN : Array Std.Usize 6#usize :=
  Array.make 6#usize [ 0#usize, 1#usize, 2#usize, 3#usize, 5#usize, 6#usize ]

/-- [gyre_helped::circuit::SQUARES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.SQUARES : Std.Usize := 0#usize

/-- [gyre_helped::circuit::CUBES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.CUBES : Std.Usize := 1#usize

/-- [gyre_helped::circuit::TIMES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.TIMES : Std.Usize := 2#usize

/-- [gyre_helped::circuit::RANGE]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.RANGE : Std.Usize := 3#usize

/-- [gyre_helped::circuit::VALUES]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.VALUES : Std.Usize := 4#usize

/-- [gyre_helped::circuit::OPEN_D]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.OPEN_D : Std.Usize := 5#usize

/-- [gyre_helped::circuit::FORMS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.FORMS : Std.Usize := 6#usize

/-- [gyre_helped::circuit::DIGITS]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.DIGITS : Std.Usize := 12#usize

/-- [gyre_helped::circuit::DONE]
    Source: 'gyre-helped/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.circuit.DONE : Std.Usize := 13#usize

/-- [gyre_helped::circuit::{impl core::clone::Clone for gyre_helped::circuit::Dest}::clone]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Dest.Insts.CoreCloneClone.clone
  (self : circuit.Dest) : Result circuit.Dest := do
  ok self

/-- Trait implementation: [gyre_helped::circuit::{impl core::clone::Clone for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Dest.Insts.CoreCloneClone : core.clone.Clone circuit.Dest := {
  clone := circuit.Dest.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::circuit::{impl core::marker::Copy for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Dest.Insts.CoreMarkerCopy : core.marker.Copy circuit.Dest := {
  cloneInst := circuit.Dest.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::circuit::{impl core::marker::StructuralPartialEq for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Dest.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq circuit.Dest := {
}

/-- [gyre_helped::circuit::{impl core::cmp::PartialEq<gyre_helped::circuit::Dest> for gyre_helped::circuit::Dest}::eq]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Dest.Insts.CoreCmpPartialEqDest.eq
  (self : circuit.Dest) (other : circuit.Dest) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | circuit.Dest.Square __self_0 =>
      match other with
      | circuit.Dest.Square __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.TritSquare __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Cube __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.TestSquare __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.TestA __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Sum __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Times __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Range __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Xi __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.R __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Short __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.D __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Form __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.Test __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | circuit.Dest.E _ => fail panic
    | circuit.Dest.E __self_0 =>
      match other with
      | circuit.Dest.Square _ => fail panic
      | circuit.Dest.TritSquare _ => fail panic
      | circuit.Dest.Cube _ => fail panic
      | circuit.Dest.TestSquare _ => fail panic
      | circuit.Dest.TestA _ => fail panic
      | circuit.Dest.Sum _ => fail panic
      | circuit.Dest.Times _ => fail panic
      | circuit.Dest.Range _ => fail panic
      | circuit.Dest.Xi _ => fail panic
      | circuit.Dest.R _ => fail panic
      | circuit.Dest.Short _ => fail panic
      | circuit.Dest.D _ => fail panic
      | circuit.Dest.Form _ => fail panic
      | circuit.Dest.Test _ => fail panic
      | circuit.Dest.E __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [gyre_helped::circuit::{impl core::cmp::PartialEq<gyre_helped::circuit::Dest> for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
impl_def circuit.Dest.Insts.CoreCmpPartialEqDest : core.cmp.PartialEq
  circuit.Dest circuit.Dest := {
  eq := circuit.Dest.Insts.CoreCmpPartialEqDest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    circuit.Dest.Insts.CoreCmpPartialEqDest
}

/-- [gyre_helped::circuit::{impl core::cmp::Eq for gyre_helped::circuit::Dest}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Dest.Insts.CoreCmpEq.assert_fields_are_eq
  (self : circuit.Dest) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::circuit::{impl core::cmp::Eq for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Dest.Insts.CoreCmpEq : core.cmp.Eq circuit.Dest := {
  partialEqInst := circuit.Dest.Insts.CoreCmpPartialEqDest
  assert_fields_are_eq := circuit.Dest.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::circuit::{impl core::fmt::Debug for gyre_helped::circuit::Dest}::fmt]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Dest.Insts.CoreFmtDebug.fmt
  (self : circuit.Dest) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | circuit.Dest.Square __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Square") __self_01
  | circuit.Dest.TritSquare __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "TritSquare")
      __self_01
  | circuit.Dest.Cube __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Cube") __self_01
  | circuit.Dest.TestSquare __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "TestSquare")
      __self_01
  | circuit.Dest.TestA __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "TestA") __self_01
  | circuit.Dest.Sum __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Sum") __self_01
  | circuit.Dest.Times __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Times") __self_01
  | circuit.Dest.Range __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Range") __self_01
  | circuit.Dest.Xi __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Xi") __self_01
  | circuit.Dest.R __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "R") __self_01
  | circuit.Dest.Short __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Short") __self_01
  | circuit.Dest.D __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "D") __self_01
  | circuit.Dest.Form __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Form") __self_01
  | circuit.Dest.Test __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Test") __self_01
  | circuit.Dest.E __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "E") __self_01

/-- Trait implementation: [gyre_helped::circuit::{impl core::fmt::Debug for gyre_helped::circuit::Dest}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Dest.Insts.CoreFmtDebug : core.fmt.Debug circuit.Dest := {
  fmt := circuit.Dest.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::circuit::{impl core::ops::drop::Drop for gyre_helped::circuit::Ready}::drop]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Ready.Insts.CoreOpsDropDrop.drop
  (self : circuit.Ready) : Result circuit.Ready := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.xi
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.x
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.e
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.m
  ok { self with xi := v, x := v1, e := v2, m := v3 }

/-- Trait implementation: [gyre_helped::circuit::{impl core::ops::drop::Drop for gyre_helped::circuit::Ready}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Ready.Insts.CoreOpsDropDrop : core.ops.drop.Drop circuit.Ready := {
  drop := circuit.Ready.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::circuit::{impl core::ops::drop::Drop for gyre_helped::circuit::Attempts}::drop]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.Insts.CoreOpsDropDrop.drop
  (self : circuit.Attempts) : Result circuit.Attempts := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.bit
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.trit
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.trit_square
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.t
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.sums
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.times
  let v6 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.test_square
  let v7 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.test_a
  let v8 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.form
  let v9 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.xi
  let v10 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.r
  let v11 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.short
  let v12 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.e
  ok
    {
      self
        with
        bit := v,
        trit := v1,
        trit_square := v2,
        t := v3,
        sums := v4,
        times := v5,
        test_square := v6,
        test_a := v7,
        form := v8,
        xi := v9,
        r := v10,
        short := v11,
        e := v12
    }

/-- Trait implementation: [gyre_helped::circuit::{impl core::ops::drop::Drop for gyre_helped::circuit::Attempts}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Attempts.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  circuit.Attempts := {
  drop := circuit.Attempts.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::new]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.new
  (view : shows.View) (a : mldsa.ring.Matrix) : Result circuit.Attempts := do
  let k ← shows.View.lanes view
  let m ← mldsa.ring.Matrix.Insts.CoreCloneClone.clone a
  let i ← circuit.BITS
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← circuit.BITS
  let i2 ← i1 * k
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 ← circuit.BITS
  let v2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let i4 ← circuit.TESTS
  let i5 ← i4 * k
  let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i5
  let i6 ← circuit.TRITS
  let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i6
  let i7 ← circuit.TRITS
  let v5 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i7
  let i8 ← circuit.TRITS
  let v6 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i8
  let i9 ← circuit.TRITS
  let v7 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i9
  let i10 ← circuit.CANDIDATES
  let v8 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i10
  let i11 ← circuit.CANDIDATES
  let i12 ← 2#usize * i11
  let v9 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i12
  let i13 ← circuit.CANDIDATES
  let i14 ← 2#usize * i13
  let v10 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i14
  let i15 ← circuit.TESTS
  let v11 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i15
  let i16 ← circuit.TESTS
  let v12 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i16
  let v13 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.N2
  let i17 ← key.N1 * k
  let v14 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i17
  let i18 ← key.N2 * k
  let v15 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i18
  let v16 ← alloc.vec.from_elem core.clone.CloneBool true key.N1
  let v17 ← alloc.vec.from_elem core.clone.CloneBool true key.N2
  let v18 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.N1
  let v19 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.N2
  let v20 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.N1
  let i19 ← key.N2 * k
  let v21 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i19
  let v22 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.N2
  let v23 ← alloc.vec.from_elem core.clone.CloneBool false k
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      view,
      lanes := k,
      a := m,
      round := circuit.SQUARES,
      dests := (alloc.vec.Vec.new circuit.Dest),
      opened := (alloc.vec.Vec.new Std.U32),
      bit := v,
      delta := v1,
      delta_point := v2,
      root := v3,
      trit := v4,
      trit_square := v5,
      over_s := v6,
      over_s2 := v7,
      t := v8,
      sums := v9,
      times := v10,
      test_square := v11,
      test_a := v12,
      form := v13,
      pick_xi := v14,
      pick_r := v15,
      same_xi := v16,
      same_r := v17,
      xi := v18,
      r := v19,
      short := v20,
      d := v21,
      e := v22,
      void := v23,
      handed := false,
      kid := a1
    }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::for_key]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.for_key
  (view : shows.View) («public» : key.Public) : Result circuit.Attempts := do
  let p ← circuit.Attempts.new view «public».stock.a
  ok { p with kid := «public».kid }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::with_wrap]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.with_wrap (self : circuit.Attempts) : Result Bool := do
  ok true

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::done]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.done (self : circuit.Attempts) : Result Bool := do
  ok (self.round >= circuit.DONE)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_trit]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.add_trit
  (self : circuit.Attempts) («show» : shows.Show) (t : Std.Usize)
  (weight : Std.U32) :
  Result shows.Show
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.trit t
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.over_s t
  let i2 ← mldsa.ring.mul weight i1
  let show1 ← shows.Show.pair «show» i i2
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.trit_square t
  let i4 ← field.neg weight
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.over_s2 t
  let i6 ← mldsa.ring.mul i4 i5
  shows.Show.pair show1 i3 i6

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_bit]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.add_bit
  (self : circuit.Attempts) («show» : shows.Show) (b : Std.Usize)
  (weight : Std.U32) :
  Result shows.Show
  := do
  let half ← mldsa.ring.mul weight field.HALF
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.bit b
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.delta_point b
  let i2 ← mldsa.ring.mul half i1
  let show1 ← shows.Show.pair «show» i i2
  shows.Show.plus show1 half

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::mask]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.mask_loop.body
  (self : circuit.Attempts) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «show»)
  | some i =>
    let i1 ← 6#usize * c
    let i2 ← circuit.M_BITS
    let i3 ← i2 + i1
    let i4 ← i3 + i
    let i5 ← 9#u32 <<< i
    let show1 ← circuit.Attempts.add_bit self «show» i4 i5
    ok (cont (iter1, show1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::mask]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.mask_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (c : Std.Usize) («show» : shows.Show) :
  Result shows.Show
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.mask_loop.body self c iter1 show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::mask]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.mask
  (self : circuit.Attempts) (c : Std.Usize) : Result shows.Show := do
  let «show» ← shows.Show.new shows.Kind.Keep
  if c >= key.N1
  then ok «show»
  else
    let i ← field.neg 288#u32
    let show1 ← shows.Show.plus «show» i
    let show2 ←
      circuit.Attempts.mask_loop { start := 0#usize, «end» := 6#usize } self c
        show1
    let i1 ← 2#usize * c
    let show3 ← circuit.Attempts.add_trit self show2 i1 3#u32
    let i2 ← 2#usize * c
    let i3 ← i2 + 1#usize
    circuit.Attempts.add_trit self show3 i3 1#u32

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.ready_loop0.body
  (v : shows.View) (k : Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let i ← j * k
    let i1 ← j + 1#usize
    let i2 ← i1 * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := i, «end» := i2 }
    let i3 ← shows.View.at v s
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 j
    let i5 ← mldsa.ring.add i3 i4
    let x1 ← alloc.vec.Vec.push x i5
    ok (cont (iter1, x1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.ready_loop0
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (x : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => circuit.Attempts.ready_loop0.body v k v1 v2 iter1 x1)
    (iter, x)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.ready_loop1.body
  (v : shows.View) (k : Std.Usize) (m : mldsa.ring.Matrix) (i : Std.Usize)
  (v1 : alloc.vec.Vec circuit.Dest) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec Std.U32)
  (v11 : alloc.vec.Vec Std.U32) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec Std.U32) (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec Std.U32) (v16 : alloc.vec.Vec Std.U32)
  (v17 : alloc.vec.Vec Std.Usize) (v18 : alloc.vec.Vec Std.Usize)
  (v19 : alloc.vec.Vec Bool) (v20 : alloc.vec.Vec Bool)
  (v21 : alloc.vec.Vec Std.U32) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec Std.U32) (v24 : alloc.vec.Vec Std.U32)
  (v25 : alloc.vec.Vec Std.U32) (v26 : alloc.vec.Vec Bool)
  (a : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (m1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m1)
  | some c =>
    let s ←
      circuit.Attempts.mask
        {
          view := v,
          lanes := k,
          a := m,
          round := i,
          dests := v1,
          opened := v2,
          bit := v3,
          delta := v4,
          delta_point := v5,
          root := v6,
          trit := v7,
          trit_square := v8,
          over_s := v9,
          over_s2 := v10,
          t := v11,
          sums := v12,
          times := v13,
          test_square := v14,
          test_a := v15,
          form := v16,
          pick_xi := v17,
          pick_r := v18,
          same_xi := v19,
          same_r := v20,
          xi := v21,
          r := v22,
          short := v23,
          d := v24,
          e := v25,
          void := v26,
          handed := true,
          kid := a
        } c
    let i1 ← shows.Show.value s
    let m2 ← alloc.vec.Vec.push m1 i1
    ok (cont (iter1, m2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.ready_loop1
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (m : mldsa.ring.Matrix) (i : Std.Usize) (v1 : alloc.vec.Vec circuit.Dest)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (v12 : alloc.vec.Vec Std.U32) (v13 : alloc.vec.Vec Std.U32)
  (v14 : alloc.vec.Vec Std.U32) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec Std.U32) (v17 : alloc.vec.Vec Std.Usize)
  (v18 : alloc.vec.Vec Std.Usize) (v19 : alloc.vec.Vec Bool)
  (v20 : alloc.vec.Vec Bool) (v21 : alloc.vec.Vec Std.U32)
  (v22 : alloc.vec.Vec Std.U32) (v23 : alloc.vec.Vec Std.U32)
  (v24 : alloc.vec.Vec Std.U32) (v25 : alloc.vec.Vec Std.U32)
  (v26 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (m1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, m2) => circuit.Attempts.ready_loop1.body v k m i v1 v2 v3 v4
      v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
      v24 v25 v26 a iter1 m2)
    (iter, m1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.ready_loop2_loop0.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let i ← j * k
    let i1 ← i + s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let row1 ← alloc.vec.Vec.push row i2
    ok (cont (iter1, row1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.ready_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (s : Std.Usize) (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => circuit.Attempts.ready_loop2_loop0.body k v s iter1
      row1)
    (iter, row)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.ready_loop2.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (d : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some s =>
    let row := alloc.vec.Vec.with_capacity Std.U32 key.N2
    let row1 ←
      circuit.Attempts.ready_loop2_loop0 { start := 0#usize, «end» := key.N2 }
        k v s row
    let d1 ← alloc.vec.Vec.push d row1
    ok (cont (iter1, d1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.ready_loop2
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (d : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, d1) => circuit.Attempts.ready_loop2.body k v iter1 d1)
    (iter, d)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::ready]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.ready
  (self : circuit.Attempts) : Result (circuit.Ready × circuit.Attempts) := do
  if self.handed
  then
    let void ← alloc.vec.from_elem core.clone.CloneBool true self.lanes
    ok
      ({
         xi := (alloc.vec.Vec.new Std.U32),
         x := (alloc.vec.Vec.new Std.U32),
         e := (alloc.vec.Vec.new Std.U32),
         m := (alloc.vec.Vec.new Std.U32),
         d := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
         void,
         kid := self.kid
       }, self)
  else
    let b ← circuit.Attempts.done self
    if b
    then
      let x := alloc.vec.Vec.with_capacity Std.U32 key.N2
      let x1 ←
        circuit.Attempts.ready_loop0 { start := 0#usize, «end» := key.N2 }
          self.view self.lanes self.r self.d x
      let m := alloc.vec.Vec.with_capacity Std.U32 key.N1
      let m1 ←
        circuit.Attempts.ready_loop1 { start := 0#usize, «end» := key.N1 }
          self.view self.lanes self.a self.round self.dests self.opened
          self.bit self.delta self.delta_point self.root self.trit
          self.trit_square self.over_s self.over_s2 self.t self.sums 
          self.times self.test_square self.test_a self.form self.pick_xi
          self.pick_r self.same_xi self.same_r self.xi self.r self.short 
          self.d self.e self.void self.kid m
      let d := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) self.lanes
      let d1 ←
        circuit.Attempts.ready_loop2 { start := 0#usize, «end» := self.lanes }
          self.lanes self.d d
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.xi
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.e
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneBool self.void
      ok
        ({
           xi := v,
           x := x1,
           e := v1,
           m := m1,
           d := d1,
           void := v2,
           kid := self.kid
         }, { self with handed := true })
    else
      let void ← alloc.vec.CloneVec.clone core.clone.CloneBool self.void
      ok
        ({
           xi := (alloc.vec.Vec.new Std.U32),
           x := (alloc.vec.Vec.new Std.U32),
           e := (alloc.vec.Vec.new Std.U32),
           m := (alloc.vec.Vec.new Std.U32),
           d := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
           void,
           kid := self.kid
         }, self)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop0.body
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (half : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some s =>
    let i ← Slice.index_usize weights s
    let i1 ← mldsa.ring.mul i field.HALF
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        half s
    let half1 := index_mut_back i1
    ok (cont (iter1, half1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (half : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, half1) => circuit.Attempts.add_picked_lanes_loop0.body weights
      iter1 half1)
    (iter, half)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1_loop0.body
  (picks : Slice Std.Usize) (row : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some u =>
    let i ← row + u
    let i1 ← Slice.index_usize picks i
    if i1 = j
    then ok (cont (iter1, false))
    else ok (cont (iter1, first))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize)
  (row : Std.Usize) (j : Std.Usize) (first : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, first1) => circuit.Attempts.add_picked_lanes_loop1_loop0.body
      picks row j iter1 first1)
    (iter, first)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1_loop1.body
  (self : circuit.Attempts) (v : alloc.vec.Vec Std.U32)
  (picks : Slice Std.Usize) (row : Std.Usize) (half : alloc.vec.Vec Std.U32)
  (j : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factor : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factor)
  | some u =>
    let i ← row + u
    let i1 ← Slice.index_usize picks i
    let i2 ←
      if i1 = j
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            half u
        let i4 ← b * self.lanes
        let i5 ← i4 + u
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            i5
        mldsa.ring.mul i3 i6
      else ok 0#u32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        factor u
    let factor1 := index_mut_back i2
    ok (cont (iter1, factor1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1_loop1
  (self : circuit.Attempts) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) (picks : Slice Std.Usize) (row : Std.Usize)
  (half : alloc.vec.Vec Std.U32) (factor : alloc.vec.Vec Std.U32)
  (j : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, factor1) => circuit.Attempts.add_picked_lanes_loop1_loop1.body
      self v picks row half j b iter1 factor1)
    (iter, factor)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1.body
  (self : circuit.Attempts) (v : shows.View) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (picks : Slice Std.Usize) (i : Std.Usize)
  (row : Std.Usize) (half : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show)
  (factor : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show ×
    (alloc.vec.Vec Std.U32)) shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «show»)
  | some s =>
    let i1 ← row + s
    let j ← Slice.index_usize picks i1
    let first ←
      circuit.Attempts.add_picked_lanes_loop1_loop0
        { start := 0#usize, «end» := s } picks row j true
    if first
    then
      let i2 ← circuit.WIDTH * j
      let b ← i2 + i
      let factor1 ←
        circuit.Attempts.add_picked_lanes_loop1_loop1 self
          { start := 0#usize, «end» := self.lanes } v2 picks row half factor j
          b
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          b
      let s1 := alloc.vec.Vec.deref factor1
      let i4 ← shows.View.at v s1
      let show1 ← shows.Show.pair «show» i3 i4
      ok (cont (iter1, show1, factor1))
    else ok (cont (iter1, «show», factor))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes_loop1
  (self : circuit.Attempts) (iter : core.ops.range.Range Std.Usize)
  (v : shows.View) (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  («show» : shows.Show) (picks : Slice Std.Usize) (i : Std.Usize)
  (row : Std.Usize) (half : alloc.vec.Vec Std.U32)
  (factor : alloc.vec.Vec Std.U32) :
  Result shows.Show
  := do
  loop
    (fun (iter1, show1, factor1) =>
      circuit.Attempts.add_picked_lanes_loop1.body self v v1 v2 picks i row
      half iter1 show1 factor1)
    (iter, «show», factor)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked_lanes]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.add_picked_lanes
  (self : circuit.Attempts) («show» : shows.Show) (picks : Slice Std.Usize)
  (c : Std.Usize) (i : Std.Usize) (weights : Slice Std.U32) :
  Result shows.Show
  := do
  let row ← c * self.lanes
  let half ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
  let half1 ←
    circuit.Attempts.add_picked_lanes_loop0
      { start := 0#usize, «end» := self.lanes } weights half
  let s := alloc.vec.Vec.deref half1
  let i1 ← shows.View.at self.view s
  let show1 ← shows.Show.plus «show» i1
  let factor ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
  circuit.Attempts.add_picked_lanes_loop1 self
    { start := 0#usize, «end» := self.lanes } self.view self.bit self.delta
    show1 picks i row half1 factor

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::add_picked]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.add_picked
  (self : circuit.Attempts) («show» : shows.Show) (picks : Slice Std.Usize)
  (same : Bool) (c : Std.Usize) (i : Std.Usize) (weight : Std.U32) :
  Result shows.Show
  := do
  if same
  then
    let i1 ← c * self.lanes
    let i2 ← Slice.index_usize picks i1
    let i3 ← circuit.WIDTH * i2
    let i4 ← i3 + i
    circuit.Attempts.add_bit self «show» i4 weight
  else
    let weights ← alloc.vec.from_elem core.clone.CloneU32 weight self.lanes
    let s := alloc.vec.Vec.deref weights
    circuit.Attempts.add_picked_lanes self «show» picks c i s

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::push]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.push
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show)
  («show» : shows.Show) (dest : circuit.Dest) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  let shows2 ← alloc.vec.Vec.push shows1 «show»
  let v ← alloc.vec.Vec.push self.dests dest
  ok ({ self with dests := v }, shows2)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::store]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.store
  (self : circuit.Attempts) (dest : circuit.Dest) (point : Std.U32) :
  Result circuit.Attempts
  := do
  match dest with
  | circuit.Dest.Square _ => ok self
  | circuit.Dest.TritSquare i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit_square i
    let v := index_mut_back point
    ok { self with trit_square := v }
  | circuit.Dest.Cube _ => ok self
  | circuit.Dest.TestSquare i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.test_square i
    let v := index_mut_back point
    ok { self with test_square := v }
  | circuit.Dest.TestA i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.test_a i
    let v := index_mut_back point
    ok { self with test_a := v }
  | circuit.Dest.Sum i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.sums i
    let v := index_mut_back point
    ok { self with sums := v }
  | circuit.Dest.Times i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.times i
    let v := index_mut_back point
    ok { self with times := v }
  | circuit.Dest.Range _ => ok self
  | circuit.Dest.Xi i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.xi i
    let v := index_mut_back point
    ok { self with xi := v }
  | circuit.Dest.R i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.r i
    let v := index_mut_back point
    ok { self with r := v }
  | circuit.Dest.Short i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.short i
    let v := index_mut_back point
    ok { self with short := v }
  | circuit.Dest.D _ => ok self
  | circuit.Dest.Form i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.form i
    let v := index_mut_back point
    ok { self with form := v }
  | circuit.Dest.Test _ => ok self
  | circuit.Dest.E i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.e i
    let v := index_mut_back point
    ok { self with e := v }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::keep_sum]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.keep_sum
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show)
  («show» : shows.Show) (dest : circuit.Dest) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  if self.lanes = 1#usize
  then
    let i ← shows.Show.value «show»
    let self1 ← circuit.Attempts.store self dest i
    ok (self1, shows1)
  else circuit.Attempts.push self shows1 «show» dest

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::opened_index]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.opened_index
  (dest : circuit.Dest) : Result (Option Std.Usize) := do
  match dest with
  | circuit.Dest.Square i => ok (some i)
  | circuit.Dest.TritSquare _ => ok none
  | circuit.Dest.Cube i => ok (some i)
  | circuit.Dest.TestSquare _ => ok none
  | circuit.Dest.TestA _ => ok none
  | circuit.Dest.Sum _ => ok none
  | circuit.Dest.Times _ => ok none
  | circuit.Dest.Range i => ok (some i)
  | circuit.Dest.Xi _ => ok none
  | circuit.Dest.R _ => ok none
  | circuit.Dest.Short _ => ok none
  | circuit.Dest.D i => ok (some i)
  | circuit.Dest.Form _ => ok none
  | circuit.Dest.Test i => ok (some i)
  | circuit.Dest.E _ => ok none

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.open_loop.body
  (k : Std.Usize) (lanes : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some s =>
    let i1 := Slice.len lanes
    let v2 ←
      if s < i1
      then do
           let i2 ← Slice.index_usize lanes s
           ct.open core.marker.CopyU32 i2
      else ok mldsa.ring.Q
    if v2 >= mldsa.ring.Q
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1
          s
      let i2 ← i * k
      let i3 ← i2 + s
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          v i3
      let v3 := index_mut_back1 0#u32
      let v4 := index_mut_back true
      ok (cont (iter1, v3, v4))
    else
      let i2 ← i * k
      let i3 ← i2 + s
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          v i3
      let v3 := index_mut_back v2
      ok (cont (iter1, v3, v1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.open_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Bool) (lanes : Slice Std.U32)
  (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v2, v3) => circuit.Attempts.open_loop.body k lanes i iter1 v2
      v3)
    (iter, v, v1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.open
  (self : circuit.Attempts) (dest : circuit.Dest) (lanes : Slice Std.U32) :
  Result circuit.Attempts
  := do
  let o ← circuit.Attempts.opened_index dest
  match o with
  | none => ok self
  | some i =>
    let (v, v1) ←
      circuit.Attempts.open_loop { start := 0#usize, «end» := self.lanes }
        self.lanes self.opened self.void lanes i
    ok { self with opened := v, void := v1 }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    shows.Fresh) (circuit.Attempts × shows.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fresh))
  | some i =>
    let (i1, fresh1) ← shows.Fresh.take fresh
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.bit i
    let v := index_mut_back i1
    ok (cont (iter1, { self with bit := v }, fresh1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (circuit.Attempts × shows.Fresh)
  := do
  loop
    (fun (iter1, self1, fresh1) => circuit.Attempts.squares_loop0.body iter1
      self1 fresh1)
    (iter, self, fresh)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    shows.Fresh) (circuit.Attempts × shows.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fresh))
  | some i =>
    let (i1, fresh1) ← shows.Fresh.take fresh
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit i
    let v := index_mut_back i1
    ok (cont (iter1, { self with trit := v }, fresh1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (circuit.Attempts × shows.Fresh)
  := do
  loop
    (fun (iter1, self1, fresh1) => circuit.Attempts.squares_loop1.body iter1
      self1 fresh1)
    (iter, self, fresh)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    shows.Fresh) (circuit.Attempts × shows.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fresh))
  | some j =>
    let (i, fresh1) ← shows.Fresh.take fresh
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.t j
    let v := index_mut_back i
    ok (cont (iter1, { self with t := v }, fresh1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) :
  Result (circuit.Attempts × shows.Fresh)
  := do
  loop
    (fun (iter1, self1, fresh1) => circuit.Attempts.squares_loop2.body iter1
      self1 fresh1)
    (iter, self, fresh)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop3.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.bit i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.bit i
    let s ← shows.Show.product i1 i2 shows.Kind.Open
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 s (circuit.Dest.Square i)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop3
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.squares_loop3.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop4.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit i
    let s ← shows.Show.product i1 i2 shows.Kind.Keep
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 s (circuit.Dest.TritSquare i)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop4
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.squares_loop4.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop body 5:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.squares_loop5.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    shows.Fresh × (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts × shows.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self, fresh))
  | some g =>
    let (t, fresh1) ← shows.Fresh.take fresh
    let s ← shows.Show.product t t shows.Kind.Keep
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 s (circuit.Dest.TestSquare g)
    ok (cont (iter1, self1, fresh1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]: loop 5:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.squares_loop5
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (fresh : shows.Fresh) (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh)
  := do
  loop
    (fun (iter1, self1, fresh1, shows2) => circuit.Attempts.squares_loop5.body
      iter1 self1 fresh1 shows2)
    (iter, self, fresh, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::squares]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.squares
  (self : circuit.Attempts) (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh)
  := do
  let i ← circuit.BITS
  let (self1, fresh1) ←
    circuit.Attempts.squares_loop0 { start := 0#usize, «end» := i } self fresh
  let i1 ← circuit.TRITS
  let (self2, fresh2) ←
    circuit.Attempts.squares_loop1 { start := 0#usize, «end» := i1 } self1
      fresh1
  let i2 ← circuit.CANDIDATES
  let (self3, fresh3) ←
    circuit.Attempts.squares_loop2 { start := 0#usize, «end» := i2 } self2
      fresh2
  let i3 ← circuit.BITS
  let i4 ← i3 * self3.lanes
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
  let i5 ← circuit.BITS
  let i6 ← circuit.TRITS
  let i7 ← i5 + i6
  let i8 ← circuit.TESTS
  let i9 ← i7 + i8
  let shows1 := alloc.vec.Vec.with_capacity shows.Show i9
  let i10 ← circuit.BITS
  let (self4, shows2) ←
    circuit.Attempts.squares_loop3 { start := 0#usize, «end» := i10 }
      { self3 with opened := v } shows1
  let i11 ← circuit.TRITS
  let (self5, shows3) ←
    circuit.Attempts.squares_loop4 { start := 0#usize, «end» := i11 } self4
      shows2
  let i12 ← circuit.TESTS
  circuit.Attempts.squares_loop5 { start := 0#usize, «end» := i12 } self5
    fresh3 shows3

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cubes_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.trit_square i
    let s ← shows.Show.product i1 i2 shows.Kind.Open
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 s (circuit.Dest.Cube i)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cubes_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.cubes_loop0.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1_loop0.body
  (self : circuit.Attempts) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : shows.Show)
  (high : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show ×
    shows.Show) (shows.Show × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← circuit.WIDTH * j
    let i2 ← i1 + i
    let low1 ← circuit.Attempts.add_bit self low i2 1#u32
    let i3 ← circuit.WIDTH * j
    let i4 ← i3 + i
    let high1 ← circuit.Attempts.add_bit self high i4 1#u32
    ok (cont (iter1, low1, high1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (j : Std.Usize) (low : shows.Show) (high : shows.Show) :
  Result (shows.Show × shows.Show)
  := do
  loop
    (fun (iter1, low1, high1) => circuit.Attempts.cubes_loop1_loop0.body self j
      iter1 low1 high1)
    (iter, low, high)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1_loop1.body
  (self : circuit.Attempts) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (high : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← circuit.WIDTH * j
    let i2 ← i1 + i
    let i3 ← mldsa.ring.Q - 1#u32
    let high1 ← circuit.Attempts.add_bit self high i2 i3
    ok (cont (iter1, high1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (j : Std.Usize) (high : shows.Show) :
  Result shows.Show
  := do
  loop
    (fun (iter1, high1) => circuit.Attempts.cubes_loop1_loop1.body self j iter1
      high1)
    (iter, high)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some j =>
    let low ← shows.Show.new shows.Kind.Keep
    let high ← shows.Show.new shows.Kind.Keep
    let low1 ← shows.Show.plus low circuit.LOW_BASE
    let i ← circuit.HIGH_BASE + 13#u32
    let high1 ← shows.Show.plus high i
    let (low2, high2) ←
      circuit.Attempts.cubes_loop1_loop0
        { start := 13#usize, «end» := circuit.WIDTH } self j low1 high1
    let high3 ←
      circuit.Attempts.cubes_loop1_loop1
        { start := 0#usize, «end» := 13#usize } self j high2
    let i1 ← 2#usize * j
    let (self1, shows2) ←
      circuit.Attempts.keep_sum self shows1 low2 (circuit.Dest.Sum i1)
    let i2 ← 2#usize * j
    let i3 ← i2 + 1#usize
    let (self2, shows3) ←
      circuit.Attempts.keep_sum self1 shows2 high3 (circuit.Dest.Sum i3)
    ok (cont (iter1, self2, shows3))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cubes_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.cubes_loop1.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop body 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cubes_loop2.body
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some g =>
    let i ← g * k
    let i1 ← g + 1#usize
    let i2 ← i1 * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        self.root { start := i, «end» := i2 }
    let beta ← shows.View.at self.view s
    let i3 ← circuit.TEST_BITS
    let i4 ← i3 + g
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.bit i4
    let i6 ← mldsa.ring.mul 2#u32 i5
    let i7 ← mldsa.ring.mul 3#u32 beta
    let factor ← mldsa.ring.add i6 i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.test_square g
    let s1 ← shows.Show.product i8 factor shows.Kind.Keep
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 s1 (circuit.Dest.TestA g)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]: loop 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cubes_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (k : Std.Usize) (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.cubes_loop2.body k iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cubes]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.cubes
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← circuit.TRITS
  let i1 ← i * self.lanes
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← circuit.CANDIDATES
  let i3 ← 2#usize * i2
  let i4 ← circuit.TRITS
  let i5 ← i4 + i3
  let i6 ← circuit.TESTS
  let i7 ← i5 + i6
  let shows1 := alloc.vec.Vec.with_capacity shows.Show i7
  let i8 ← circuit.TRITS
  let (self1, shows2) ←
    circuit.Attempts.cubes_loop0 { start := 0#usize, «end» := i8 }
      { self with opened := v } shows1
  let i9 ← circuit.CANDIDATES
  let (self2, shows3) ←
    circuit.Attempts.cubes_loop1 { start := 0#usize, «end» := i9 } self1 shows2
  let i10 ← circuit.TESTS
  circuit.Attempts.cubes_loop2 { start := 0#usize, «end» := i10 } self2
    self.lanes shows3

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::times]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.impl.times_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some h =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.t j
    let i1 ← 2#usize * j
    let i2 ← i1 + h
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.sums i2
    let «show» ← shows.Show.product i i3 shows.Kind.Keep
    let i4 ← 2#usize * j
    let i5 ← i4 + h
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 «show» (circuit.Dest.Times i5)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::times]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.impl.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) (j : Std.Usize) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.impl.times_loop0_loop0.body
      j iter1 self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::times]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.impl.times_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some j =>
    let (self1, shows2) ←
      circuit.Attempts.impl.times_loop0_loop0
        { start := 0#usize, «end» := 2#usize } self shows1 j
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::times]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.impl.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.impl.times_loop0.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::times]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.impl.times
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← circuit.CANDIDATES
  let i1 ← 2#usize * i
  let shows1 := alloc.vec.Vec.with_capacity shows.Show i1
  let i2 ← circuit.CANDIDATES
  circuit.Attempts.impl.times_loop0 { start := 0#usize, «end» := i2 } self
    shows1

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::range]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.range_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some j =>
    let i ← 2#usize * j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.times i
    let i2 ← 2#usize * j
    let i3 ← i2 + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.times i3
    let «show» ← shows.Show.product i1 i4 shows.Kind.Open
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 «show» (circuit.Dest.Range j)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::range]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.range_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.range_loop.body iter1 self1
      shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::range]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.range
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← circuit.CANDIDATES
  let i1 ← i * self.lanes
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← circuit.CANDIDATES
  let shows1 := alloc.vec.Vec.with_capacity shows.Show i2
  let i3 ← circuit.CANDIDATES
  circuit.Attempts.range_loop { start := 0#usize, «end» := i3 }
    { self with opened := v } shows1

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::short_of]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.short_of_loop0.body
  (self : circuit.Attempts) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    (circuit.Attempts × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «show»))
  | some i =>
    let s := alloc.vec.Vec.deref self.pick_xi
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.same_xi c
    let i1 ← i - 3#usize
    let i2 ← 1#u32 <<< i1
    let show1 ← circuit.Attempts.add_picked self «show» s b c i i2
    ok (cont (iter1, show1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::short_of]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.short_of_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (c : Std.Usize) («show» : shows.Show) :
  Result (circuit.Attempts × shows.Show)
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.short_of_loop0.body self c iter1
      show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::short_of]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.short_of_loop1.body
  (self : circuit.Attempts) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «show»)
  | some i =>
    let i1 ← 6#usize * c
    let i2 ← circuit.M_BITS
    let i3 ← i2 + i1
    let i4 ← i3 + i
    let i5 ← 9#u32 <<< i
    let i6 ← field.neg i5
    let show1 ← circuit.Attempts.add_bit self «show» i4 i6
    ok (cont (iter1, show1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::short_of]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.short_of_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (c : Std.Usize) («show» : shows.Show) :
  Result shows.Show
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.short_of_loop1.body self c iter1
      show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::short_of]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.short_of
  (self : circuit.Attempts) (c : Std.Usize) : Result shows.Show := do
  let «show» ← shows.Show.new shows.Kind.Keep
  let i ← mldsa.ring.Q - circuit.Y0
  let i1 ← mldsa.ring.add 288#u32 i
  let show1 ← shows.Show.plus «show» i1
  let (self1, show2) ←
    circuit.Attempts.short_of_loop0
      { start := 3#usize, «end» := circuit.WIDTH } self c show1
  let show3 ←
    circuit.Attempts.short_of_loop1 { start := 0#usize, «end» := 6#usize }
      self1 c show2
  let i2 ← 2#usize * c
  let i3 ← field.neg 3#u32
  let show4 ← circuit.Attempts.add_trit self1 show3 i2 i3
  let i4 ← 2#usize * c
  let i5 ← i4 + 1#usize
  let i6 ← field.neg 1#u32
  circuit.Attempts.add_trit self1 show4 i5 i6

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.values_loop0_loop0.body
  (self : circuit.Attempts) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xi : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    (circuit.Attempts × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xi))
  | some i =>
    let s := alloc.vec.Vec.deref self.pick_xi
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.same_xi c
    let i1 ← 1#u32 <<< i
    let xi1 ← circuit.Attempts.add_picked self xi s b c i i1
    ok (cont (iter1, xi1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (c : Std.Usize) (xi : shows.Show) :
  Result (circuit.Attempts × shows.Show)
  := do
  loop
    (fun (iter1, xi1) => circuit.Attempts.values_loop0_loop0.body self c iter1
      xi1)
    (iter, xi)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.values_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some c =>
    let xi ← shows.Show.new shows.Kind.Keep
    let (self1, xi1) ←
      circuit.Attempts.values_loop0_loop0
        { start := 0#usize, «end» := circuit.WIDTH } self c xi
    let (self2, shows2) ←
      circuit.Attempts.keep_sum self1 shows1 xi1 (circuit.Dest.Xi c)
    ok (cont (iter1, self2, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.values_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.values_loop0.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.values_loop1_loop0.body
  (self : circuit.Attempts) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    (circuit.Attempts × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, r))
  | some i =>
    let s := alloc.vec.Vec.deref self.pick_r
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.same_r j
    let i1 ← 1#u32 <<< i
    let r1 ← circuit.Attempts.add_picked self r s b j i i1
    ok (cont (iter1, r1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.values_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (j : Std.Usize) (r : shows.Show) :
  Result (circuit.Attempts × shows.Show)
  := do
  loop
    (fun (iter1, r1) => circuit.Attempts.values_loop1_loop0.body self j iter1
      r1)
    (iter, r)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.values_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some j =>
    let r ← shows.Show.new shows.Kind.Keep
    let (self1, r1) ←
      circuit.Attempts.values_loop1_loop0
        { start := 0#usize, «end» := circuit.WIDTH } self j r
    let (self2, shows2) ←
      circuit.Attempts.keep_sum self1 shows1 r1 (circuit.Dest.R j)
    ok (cont (iter1, self2, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.values_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.values_loop1.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop body 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.values_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some c =>
    let short ← circuit.Attempts.short_of self c
    let (self1, shows2) ←
      circuit.Attempts.keep_sum self shows1 short (circuit.Dest.Short c)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]: loop 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.values_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.values_loop2.body iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::values]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.values
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← 2#usize * key.N1
  let i1 ← i + key.N2
  let shows1 := alloc.vec.Vec.with_capacity shows.Show i1
  let (self1, shows2) ←
    circuit.Attempts.values_loop0 { start := 0#usize, «end» := key.N1 } self
      shows1
  let (self2, shows3) ←
    circuit.Attempts.values_loop1 { start := 0#usize, «end» := key.N2 } self1
      shows2
  circuit.Attempts.values_loop2 { start := 0#usize, «end» := key.N1 } self2
    shows3

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open_d]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.open_d_loop0_loop0.body
  (v : shows.View) (i : Std.Usize) (m : mldsa.ring.Matrix) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec circuit.Dest) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec Std.U32)
  (v11 : alloc.vec.Vec Std.U32) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec Std.U32) (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec Std.U32) (v16 : alloc.vec.Vec Std.U32)
  (v17 : alloc.vec.Vec Std.Usize) (v18 : alloc.vec.Vec Std.Usize)
  (v19 : alloc.vec.Vec Bool) (v20 : alloc.vec.Vec Bool)
  (v21 : alloc.vec.Vec Std.U32) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec Std.U32) (v24 : alloc.vec.Vec Std.U32)
  (v25 : alloc.vec.Vec Std.U32) (v26 : alloc.vec.Vec Bool) (b : Bool)
  (a : Array Std.U8 64#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «show»)
  | some i2 =>
    let i3 ← 4#usize * j
    let i4 ← circuit.U_BITS
    let i5 ← i4 + i3
    let i6 ← i5 + i2
    let i7 ← 1#u32 <<< i2
    let show1 ←
      circuit.Attempts.add_bit
        {
          view := v,
          lanes := i,
          a := m,
          round := i1,
          dests := v1,
          opened := v2,
          bit := v3,
          delta := v4,
          delta_point := v5,
          root := v6,
          trit := v7,
          trit_square := v8,
          over_s := v9,
          over_s2 := v10,
          t := v11,
          sums := v12,
          times := v13,
          test_square := v14,
          test_a := v15,
          form := v16,
          pick_xi := v17,
          pick_r := v18,
          same_xi := v19,
          same_r := v20,
          xi := v21,
          r := v22,
          short := v23,
          d := v24,
          e := v25,
          void := v26,
          handed := b,
          kid := a
        } «show» i6 i7
    ok (cont (iter1, show1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open_d]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.open_d_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (i : Std.Usize)
  (m : mldsa.ring.Matrix) (i1 : Std.Usize) (v1 : alloc.vec.Vec circuit.Dest)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (v12 : alloc.vec.Vec Std.U32) (v13 : alloc.vec.Vec Std.U32)
  (v14 : alloc.vec.Vec Std.U32) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec Std.U32) (v17 : alloc.vec.Vec Std.Usize)
  (v18 : alloc.vec.Vec Std.Usize) (v19 : alloc.vec.Vec Bool)
  (v20 : alloc.vec.Vec Bool) (v21 : alloc.vec.Vec Std.U32)
  (v22 : alloc.vec.Vec Std.U32) (v23 : alloc.vec.Vec Std.U32)
  (v24 : alloc.vec.Vec Std.U32) (v25 : alloc.vec.Vec Std.U32)
  (v26 : alloc.vec.Vec Bool) (b : Bool) (a : Array Std.U8 64#usize)
  (j : Std.Usize) («show» : shows.Show) :
  Result shows.Show
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.open_d_loop0_loop0.body v i m i1 v1
      v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
      v22 v23 v24 v25 v26 b a j iter1 show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open_d]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.open_d_loop0.body
  (ay : alloc.vec.Vec Std.U32) (constant : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) (circuit.Attempts × (alloc.vec.Vec
    shows.Show)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shows1))
  | some j =>
    let «show» ← shows.Show.new shows.Kind.Open
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ay j
    let i1 ← mldsa.ring.mul 16#u32 i
    let i2 ← mldsa.ring.add i1 constant
    let show1 ← shows.Show.plus «show» i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.r j
    let i4 ← field.neg i3
    let show2 ← shows.Show.plus show1 i4
    let i5 ← 2#usize * key.N1
    let i6 ← 2#usize * j
    let i7 ← i5 + i6
    let show3 ← circuit.Attempts.add_trit self show2 i7 48#u32
    let i8 ← 2#usize * key.N1
    let i9 ← 2#usize * j
    let i10 ← i8 + i9
    let i11 ← i10 + 1#usize
    let show4 ← circuit.Attempts.add_trit self show3 i11 16#u32
    let i12 ← circuit.P_BITS
    let i13 ← i12 + j
    let show5 ← circuit.Attempts.add_bit self show4 i13 144#u32
    let show6 ←
      circuit.Attempts.open_d_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self.view self.lanes self.a
        self.round self.dests self.opened self.bit self.delta self.delta_point
        self.root self.trit self.trit_square self.over_s self.over_s2 
        self.t self.sums self.times self.test_square self.test_a self.form
        self.pick_xi self.pick_r self.same_xi self.same_r self.xi self.r
        self.short self.d self.e self.void self.handed self.kid j show5
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 show6 (circuit.Dest.D j)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open_d]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.open_d_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (ay : alloc.vec.Vec Std.U32) (constant : Std.U32)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (circuit.Attempts × (alloc.vec.Vec shows.Show))
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.open_d_loop0.body ay
      constant iter1 self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::open_d]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.open_d
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← key.N2 * self.lanes
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let s := alloc.vec.Vec.deref self.short
  let ay ← shows.apply self.a s
  let i1 ← mldsa.ring.mul 16#u32 circuit.GAMMA2
  let i2 ← field.neg 80#u32
  let constant ← mldsa.ring.add i1 i2
  let shows1 := alloc.vec.Vec.with_capacity shows.Show key.N2
  let (self1, shows2) ←
    circuit.Attempts.open_d_loop0 { start := 0#usize, «end» := key.N2 }
      { self with opened := v } ay constant shows1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) ay
  ok (shows2, self1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::theta]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.theta
  (self : circuit.Attempts) (j : Std.Usize) (s : Std.Usize) :
  Result Std.U32
  := do
  let i ← j * self.lanes
  let i1 ← i + s
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
      self.d i1
  let i3 ← mldsa.ring.Q - i2
  let i4 ← i3 + 512#u32
  i4 >>> 10#i32

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::borrow_form]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.borrow_form_loop.body
  (self : circuit.Attempts) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    (circuit.Attempts × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «show»))
  | some i =>
    let s := alloc.vec.Vec.deref self.pick_r
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.same_r j
    let i1 ← 1#u32 <<< i
    let show1 ← circuit.Attempts.add_picked self «show» s b j i i1
    let i2 ← 4#usize * j
    let i3 ← circuit.U_BITS
    let i4 ← i3 + i2
    let i5 ← i4 + i
    let i6 ← 1#u32 <<< i
    let i7 ← field.neg i6
    let show2 ← circuit.Attempts.add_bit self show1 i5 i7
    ok (cont (iter1, show2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::borrow_form]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.borrow_form_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  («show» : shows.Show) (j : Std.Usize) :
  Result (circuit.Attempts × shows.Show)
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.borrow_form_loop.body self j iter1
      show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::borrow_form]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.borrow_form
  (self : circuit.Attempts) («show» : shows.Show) (j : Std.Usize) :
  Result shows.Show
  := do
  let wrap ← circuit.Attempts.with_wrap self
  let i ← Array.index_usize circuit.BORROW 0#usize
  let i1 ← mldsa.ring.add i 8#u32
  let show1 ← shows.Show.plus «show» i1
  let (self1, show2) ←
    circuit.Attempts.borrow_form_loop { start := 0#usize, «end» := 3#usize }
      self show1 j
  let s := alloc.vec.Vec.deref self1.pick_r
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
      self1.same_r j
  let i2 ← Array.index_usize circuit.BORROW 1#usize
  let show3 ← circuit.Attempts.add_picked self1 show2 s b j 3#usize i2
  let i3 ← 4#usize * j
  let i4 ← circuit.U_BITS
  let i5 ← i4 + i3
  let i6 ← i5 + 3#usize
  let i7 ← Array.index_usize circuit.BORROW 2#usize
  let show4 ← circuit.Attempts.add_bit self1 show3 i6 i7
  if wrap
  then
    let i8 ← 3#usize * j
    let i9 ← circuit.TEST_BITS
    let i10 ← i9 + i8
    let i11 ← i10 + 1#usize
    let i12 ← field.neg 1#u32
    circuit.Attempts.add_bit self1 show4 i11 i12
  else ok show4

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.form_of_loop0.body
  (v : shows.View) (k : Std.Usize) (m : mldsa.ring.Matrix) (i : Std.Usize)
  (v1 : alloc.vec.Vec circuit.Dest) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec Std.U32)
  (v11 : alloc.vec.Vec Std.U32) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec Std.U32) (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec Std.U32) (v16 : alloc.vec.Vec Std.U32)
  (v17 : alloc.vec.Vec Std.Usize) (v18 : alloc.vec.Vec Std.Usize)
  (v19 : alloc.vec.Vec Bool) (v20 : alloc.vec.Vec Bool)
  (v21 : alloc.vec.Vec Std.U32) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec Std.U32) (v24 : alloc.vec.Vec Std.U32)
  (v25 : alloc.vec.Vec Std.U32) (v26 : alloc.vec.Vec Bool) (b : Bool)
  (a : Array Std.U8 64#usize) (g : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tau : alloc.vec.Vec Std.Usize)
  (constant : alloc.vec.Vec Std.U32) (carry : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tau, constant, carry))
  | some s =>
    let theta ←
      circuit.Attempts.theta
        {
          view := v,
          lanes := k,
          a := m,
          round := i,
          dests := v1,
          opened := v2,
          bit := v3,
          delta := v4,
          delta_point := v5,
          root := v6,
          trit := v7,
          trit_square := v8,
          over_s := v9,
          over_s2 := v10,
          t := v11,
          sums := v12,
          times := v13,
          test_square := v14,
          test_a := v15,
          form := v16,
          pick_xi := v17,
          pick_r := v18,
          same_xi := v19,
          same_r := v20,
          xi := v21,
          r := v22,
          short := v23,
          d := v24,
          e := v25,
          void := v26,
          handed := b,
          kid := a
        } j s
    let i1 ←
      if g = 0#usize
      then
        do
        let i2 ← theta >>> 1#i32
        let i3 ← lift (i2 &&& 63#u32)
        ok (UScalar.cast .Usize i3)
      else do
           let i2 ← theta >>> 7#i32
           ok (UScalar.cast .Usize i2)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tau s
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        carry s
    let i2 ← lift (theta &&& 1#u32)
    let tau1 := index_mut_back i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tau1 s
    let a1 ← Array.index_usize circuit.TABLE i3
    let i4 ← Array.index_usize a1 4#usize
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        constant s
    if g = 0#usize
    then
      let constant1 := index_mut_back2 i4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          constant1 s
      let carry1 := index_mut_back1 i2
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          carry1 s
      let i7 ← 1#u32 - i6
      let i8 ← mldsa.ring.add i5 i7
      let (_, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          constant1 s
      let constant2 := index_mut_back3 i8
      ok (cont (iter1, tau1, constant2, carry1))
    else
      let constant1 := index_mut_back2 i4
      let carry1 := index_mut_back1 i2
      ok (cont (iter1, tau1, constant1, carry1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.form_of_loop0
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (m : mldsa.ring.Matrix) (i : Std.Usize) (v1 : alloc.vec.Vec circuit.Dest)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (v12 : alloc.vec.Vec Std.U32) (v13 : alloc.vec.Vec Std.U32)
  (v14 : alloc.vec.Vec Std.U32) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec Std.U32) (v17 : alloc.vec.Vec Std.Usize)
  (v18 : alloc.vec.Vec Std.Usize) (v19 : alloc.vec.Vec Bool)
  (v20 : alloc.vec.Vec Bool) (v21 : alloc.vec.Vec Std.U32)
  (v22 : alloc.vec.Vec Std.U32) (v23 : alloc.vec.Vec Std.U32)
  (v24 : alloc.vec.Vec Std.U32) (v25 : alloc.vec.Vec Std.U32)
  (v26 : alloc.vec.Vec Bool) (b : Bool) (a : Array Std.U8 64#usize)
  (g : Std.Usize) (j : Std.Usize) (tau : alloc.vec.Vec Std.Usize)
  (constant : alloc.vec.Vec Std.U32) (carry : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  loop
    (fun (iter1, tau1, constant1, carry1) =>
      circuit.Attempts.form_of_loop0.body v k m i v1 v2 v3 v4 v5 v6 v7 v8 v9
      v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 b a g
      j iter1 tau1 constant1 carry1)
    (iter, tau, constant, carry)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.form_of_loop1_loop0.body
  (tau : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) tau
        s
    let i2 ← Array.index_usize circuit.COLUMN i
    let a ← Array.index_usize circuit.TABLE i1
    let i3 ← Array.index_usize a i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        weights s
    let weights1 := index_mut_back i3
    ok (cont (iter1, weights1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.form_of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (tau : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U32) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, weights1) => circuit.Attempts.form_of_loop1_loop0.body tau i
      iter1 weights1)
    (iter, weights)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.form_of_loop1.body
  (v : shows.View) (k : Std.Usize) (m : mldsa.ring.Matrix) (i : Std.Usize)
  (v1 : alloc.vec.Vec circuit.Dest) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec Std.U32)
  (v11 : alloc.vec.Vec Std.U32) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec Std.U32) (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec Std.U32) (v16 : alloc.vec.Vec Std.U32)
  (v17 : alloc.vec.Vec Std.Usize) (v18 : alloc.vec.Vec Std.Usize)
  (v19 : alloc.vec.Vec Bool) (v20 : alloc.vec.Vec Bool)
  (v21 : alloc.vec.Vec Std.U32) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec Std.U32) (v24 : alloc.vec.Vec Std.U32)
  (v25 : alloc.vec.Vec Std.U32) (v26 : alloc.vec.Vec Bool) (b : Bool)
  (a : Array Std.U8 64#usize) (j : Std.Usize) (tau : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («show» : shows.Show) (weights : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show ×
    (alloc.vec.Vec Std.U32)) shows.Show)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «show»)
  | some i1 =>
    let weights1 ←
      circuit.Attempts.form_of_loop1_loop0 { start := 0#usize, «end» := k } tau
        weights i1
    let s := alloc.vec.Vec.deref v18
    let i2 ← first + i1
    let s1 := alloc.vec.Vec.deref weights1
    let show1 ←
      circuit.Attempts.add_picked_lanes
        {
          view := v,
          lanes := k,
          a := m,
          round := i,
          dests := v1,
          opened := v2,
          bit := v3,
          delta := v4,
          delta_point := v5,
          root := v6,
          trit := v7,
          trit_square := v8,
          over_s := v9,
          over_s2 := v10,
          t := v11,
          sums := v12,
          times := v13,
          test_square := v14,
          test_a := v15,
          form := v16,
          pick_xi := v17,
          pick_r := v18,
          same_xi := v19,
          same_r := v20,
          xi := v21,
          r := v22,
          short := v23,
          d := v24,
          e := v25,
          void := v26,
          handed := b,
          kid := a
        } «show» s j i2 s1
    ok (cont (iter1, show1, weights1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.form_of_loop1
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (m : mldsa.ring.Matrix) (i : Std.Usize) (v1 : alloc.vec.Vec circuit.Dest)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (v12 : alloc.vec.Vec Std.U32) (v13 : alloc.vec.Vec Std.U32)
  (v14 : alloc.vec.Vec Std.U32) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec Std.U32) (v17 : alloc.vec.Vec Std.Usize)
  (v18 : alloc.vec.Vec Std.Usize) (v19 : alloc.vec.Vec Bool)
  (v20 : alloc.vec.Vec Bool) (v21 : alloc.vec.Vec Std.U32)
  (v22 : alloc.vec.Vec Std.U32) (v23 : alloc.vec.Vec Std.U32)
  (v24 : alloc.vec.Vec Std.U32) (v25 : alloc.vec.Vec Std.U32)
  (v26 : alloc.vec.Vec Bool) (b : Bool) (a : Array Std.U8 64#usize)
  (j : Std.Usize) («show» : shows.Show) (tau : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) (weights : alloc.vec.Vec Std.U32) :
  Result shows.Show
  := do
  loop
    (fun (iter1, show1, weights1) => circuit.Attempts.form_of_loop1.body v k m
      i v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
      v21 v22 v23 v24 v25 v26 b a j tau first iter1 show1 weights1)
    (iter, «show», weights)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::form_of]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.form_of
  (self : circuit.Attempts) (g : Std.Usize) (j : Std.Usize) :
  Result shows.Show
  := do
  let «show» ← shows.Show.new shows.Kind.Keep
  if g = 2#usize
  then circuit.Attempts.borrow_form self «show» j
  else
    let tau ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.lanes
    let constant ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
    let carry ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
    let (tau1, constant1, carry1) ←
      circuit.Attempts.form_of_loop0 { start := 0#usize, «end» := self.lanes }
        self.view self.lanes self.a self.round self.dests self.opened 
        self.bit self.delta self.delta_point self.root self.trit
        self.trit_square self.over_s self.over_s2 self.t self.sums self.times
        self.test_square self.test_a self.form self.pick_xi self.pick_r
        self.same_xi self.same_r self.xi self.r self.short self.d self.e
        self.void self.handed self.kid g j tau constant carry
    let s := alloc.vec.Vec.deref constant1
    let i ← shows.View.at self.view s
    let show1 ← shows.Show.plus «show» i
    let show2 ←
      if g = 0#usize
      then
        let s1 := alloc.vec.Vec.deref self.pick_r
        let s2 := alloc.vec.Vec.deref carry1
        circuit.Attempts.add_picked_lanes self show1 s1 j 10#usize s2
      else
        do
        let i1 ← 3#usize * j
        let i2 ← circuit.TEST_BITS
        let i3 ← i2 + i1
        circuit.Attempts.add_bit self show1 i3 1#u32
    let first ← if g = 0#usize
                then ok 11#usize
                else ok 17#usize
    let weights ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
    circuit.Attempts.form_of_loop1 { start := 0#usize, «end» := 6#usize }
      self.view self.lanes self.a self.round self.dests self.opened self.bit
      self.delta self.delta_point self.root self.trit self.trit_square
      self.over_s self.over_s2 self.t self.sums self.times self.test_square
      self.test_a self.form self.pick_xi self.pick_r self.same_xi self.same_r
      self.xi self.r self.short self.d self.e self.void self.handed self.kid j
      show2 tau1 first weights

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::forms]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.forms_loop.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some j =>
    let form ← circuit.Attempts.form_of self g j
    let (self1, shows2) ←
      circuit.Attempts.keep_sum self shows1 form (circuit.Dest.Form j)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::forms]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.forms_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (g : Std.Usize) (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.forms_loop.body g iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::forms]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.forms
  (self : circuit.Attempts) (g : Std.Usize) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let shows1 := alloc.vec.Vec.with_capacity shows.Show key.N2
  circuit.Attempts.forms_loop { start := 0#usize, «end» := key.N2 } self g
    shows1

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::tests]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.tests_loop.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some j =>
    let i ← 3#usize * j
    let i1 ← i + g
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.test_a i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.form j
    let «show» ← shows.Show.product i2 i3 shows.Kind.Open
    let (self1, shows2) ←
      circuit.Attempts.push self shows1 «show» (circuit.Dest.Test j)
    ok (cont (iter1, self1, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::tests]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.tests_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (g : Std.Usize) (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.tests_loop.body g iter1
      self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::tests]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.tests
  (self : circuit.Attempts) (g : Std.Usize) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let i ← key.N2 * self.lanes
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let shows1 := alloc.vec.Vec.with_capacity shows.Show key.N2
  circuit.Attempts.tests_loop { start := 0#usize, «end» := key.N2 }
    { self with opened := v } g shows1

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::digits]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.digits_loop0_loop0.body
  (self : circuit.Attempts) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shows.Show)
    (circuit.Attempts × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «show»))
  | some i =>
    let s := alloc.vec.Vec.deref self.pick_r
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.same_r j
    let i1 ← 1#u32 <<< i
    let show1 ← circuit.Attempts.add_picked self «show» s b j i i1
    let i2 ← 4#usize * j
    let i3 ← circuit.U_BITS
    let i4 ← i3 + i2
    let i5 ← i4 + i
    let i6 ← 1#u32 <<< i
    let i7 ← field.neg i6
    let show2 ← circuit.Attempts.add_bit self show1 i5 i7
    ok (cont (iter1, show2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::digits]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.digits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (j : Std.Usize) («show» : shows.Show) :
  Result (circuit.Attempts × shows.Show)
  := do
  loop
    (fun (iter1, show1) => circuit.Attempts.digits_loop0_loop0.body self j
      iter1 show1)
    (iter, «show»)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::digits]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.digits_loop0.body
  (wrap : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts ×
    (alloc.vec.Vec shows.Show)) ((alloc.vec.Vec shows.Show) ×
    circuit.Attempts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shows1, self))
  | some j =>
    let «show» ← shows.Show.new shows.Kind.Keep
    let (self1, show1) ←
      circuit.Attempts.digits_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self j «show»
    let show2 ←
      if wrap
      then
        do
        let i ← 3#usize * j
        let i1 ← circuit.TEST_BITS
        let i2 ← i1 + i
        let i3 ← i2 + 1#usize
        let i4 ← field.neg 1#u32
        circuit.Attempts.add_bit self1 show1 i3 i4
      else ok show1
    let i ← 3#usize * j
    let i1 ← circuit.TEST_BITS
    let i2 ← i1 + i
    let i3 ← i2 + 2#usize
    let show3 ← circuit.Attempts.add_bit self1 show2 i3 16#u32
    let (self2, shows2) ←
      circuit.Attempts.keep_sum self1 shows1 show3 (circuit.Dest.E j)
    ok (cont (iter1, self2, shows2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::digits]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.digits_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (wrap : Bool) (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  loop
    (fun (iter1, self1, shows2) => circuit.Attempts.digits_loop0.body wrap
      iter1 self1 shows2)
    (iter, self, shows1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::digits]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.digits
  (self : circuit.Attempts) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts)
  := do
  let wrap ← circuit.Attempts.with_wrap self
  let shows1 := alloc.vec.Vec.with_capacity shows.Show key.N2
  circuit.Attempts.digits_loop0 { start := 0#usize, «end» := key.N2 } self wrap
    shows1

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::build]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.build
  (self : circuit.Attempts) (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh)
  := do
  if self.round = circuit.SQUARES
  then circuit.Attempts.squares self fresh
  else
    if self.round = circuit.CUBES
    then let (v, self1) ← circuit.Attempts.cubes self
         ok (v, self1, fresh)
    else
      if self.round = circuit.TIMES
      then
        let (v, self1) ← circuit.Attempts.impl.times self
        ok (v, self1, fresh)
      else
        if self.round = circuit.RANGE
        then let (v, self1) ← circuit.Attempts.range self
             ok (v, self1, fresh)
        else
          if self.round = circuit.VALUES
          then
            let (v, self1) ← circuit.Attempts.values self
            ok (v, self1, fresh)
          else
            if self.round = circuit.OPEN_D
            then
              let (v, self1) ← circuit.Attempts.open_d self
              ok (v, self1, fresh)
            else
              if self.round < circuit.DIGITS
              then
                let i ← self.round - circuit.FORMS
                let i1 ← i % 2#usize
                if i1 = 0#usize
                then
                  let i2 ← self.round - circuit.FORMS
                  let i3 ← i2 / 2#usize
                  let (v, self1) ← circuit.Attempts.forms self i3
                  ok (v, self1, fresh)
                else
                  let i2 ← self.round - circuit.FORMS
                  let i3 ← i2 / 2#usize
                  let (v, self1) ← circuit.Attempts.tests self i3
                  ok (v, self1, fresh)
              else
                if self.round = circuit.DIGITS
                then
                  let (v, self1) ← circuit.Attempts.digits self
                  ok (v, self1, fresh)
                else ok (alloc.vec.Vec.new shows.Show, self, fresh)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.roots_loop0.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Bool)
  (roots : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, roots))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let o1 ← field.low_root i1
    let r ← match o1 with
            | none => ok 0#u32
            | some r1 => ok r1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        roots i
    let roots1 := index_mut_back r
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        roots1 i
    if i2 = 0#u32
    then
      let i3 ← i % k
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1
          i3
      let v2 := index_mut_back1 true
      ok (cont (iter1, v2, roots1))
    else ok (cont (iter1, v1, roots1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.roots_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Bool)
  (roots : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v2, roots1) => circuit.Attempts.roots_loop0.body k v iter1 v2
      roots1)
    (iter, v1, roots)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.roots_loop1.body
  (v : shows.View) (k : Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some i =>
    let i1 ← i * k
    let i2 ← i + 1#usize
    let i3 ← i2 * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := i1, «end» := i3 }
    let i4 ← shows.View.at v s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 i
    let v3 := index_mut_back i4
    ok (cont (iter1, v3))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.roots_loop1
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v3) => circuit.Attempts.roots_loop1.body v k v1 iter1 v3)
    (iter, v2)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.roots_loop2.body
  (k : Std.Usize) (roots : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some g =>
    let i ← circuit.TEST_BITS
    let i1 ← i * k
    let i2 ← i1 + g
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) roots
        i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        g
    let v1 := index_mut_back i3
    ok (cont (iter1, v1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.roots_loop2
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (roots : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => circuit.Attempts.roots_loop2.body k roots iter1 v1)
    (iter, v)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::roots]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.roots
  (self : circuit.Attempts) : Result circuit.Attempts := do
  let i ← circuit.BITS
  let i1 ← i * self.lanes
  let roots ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← circuit.BITS
  let i3 ← i2 * self.lanes
  let (v, roots1) ←
    circuit.Attempts.roots_loop0 { start := 0#usize, «end» := i3 } self.lanes
      self.opened self.void roots
  let s := alloc.vec.Vec.deref roots1
  let v1 ← field.inverses s
  let i4 ← circuit.BITS
  let v2 ←
    circuit.Attempts.roots_loop1 { start := 0#usize, «end» := i4 } self.view
      self.lanes v1 self.delta_point
  let i5 ← circuit.TESTS
  let i6 ← i5 * self.lanes
  let v3 ←
    circuit.Attempts.roots_loop2 { start := 0#usize, «end» := i6 } self.lanes
      self.root roots1
  ok { self with delta := v1, delta_point := v2, root := v3, void := v }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop0.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Bool)
  (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, s))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let o1 ← field.cube_root i1
    let r ← match o1 with
            | none => ok 0#u32
            | some r1 => ok r1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        i
    let s1 := index_mut_back r
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s1 i
    if i2 = 0#u32
    then
      let i3 ← i % k
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1
          i3
      let v2 := index_mut_back1 true
      ok (cont (iter1, v2, s1))
    else ok (cont (iter1, v1, s1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Bool)
  (s : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v2, s1) => circuit.Attempts.cube_roots_loop0.body k v iter1 v2
      s1)
    (iter, v1, s)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop1_loop0.body
  (k : Std.Usize) (inverse_s : alloc.vec.Vec Std.U32) (scale : Std.U32)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (one : alloc.vec.Vec Std.U32) (two : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (one, two))
  | some u =>
    let i ← t * k
    let i1 ← i + u
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse_s i1
    let i2 ← mldsa.ring.mul scale v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        one u
    let one1 := index_mut_back i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) one1
        u
    let i4 ← mldsa.ring.mul i3 v
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        two u
    let two1 := index_mut_back1 i4
    ok (cont (iter1, one1, two1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (inverse_s : alloc.vec.Vec Std.U32) (scale : Std.U32)
  (one : alloc.vec.Vec Std.U32) (two : alloc.vec.Vec Std.U32) (t : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, one1, two1) => circuit.Attempts.cube_roots_loop1_loop0.body k
      inverse_s scale t iter1 one1 two1)
    (iter, one, two)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop1.body
  (v : shows.View) (k : Std.Usize) (inverse_s : alloc.vec.Vec Std.U32)
  (scale : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (one : alloc.vec.Vec Std.U32) (two : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some t =>
    let (one1, two1) ←
      circuit.Attempts.cube_roots_loop1_loop0 { start := 0#usize, «end» := k }
        k inverse_s scale one two t
    let s := alloc.vec.Vec.deref one1
    let i ← shows.View.at v s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 t
    let s1 := alloc.vec.Vec.deref two1
    let i1 ← shows.View.at v s1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 t
    let v3 := index_mut_back1 i1
    let v4 := index_mut_back i
    ok (cont (iter1, v4, v3, one1, two1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.cube_roots_loop1
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (inverse_s : alloc.vec.Vec Std.U32) (scale : Std.U32)
  (one : alloc.vec.Vec Std.U32) (two : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v3, v4, one1, two1) => circuit.Attempts.cube_roots_loop1.body
      v k inverse_s scale iter1 v3 v4 one1 two1)
    (iter, v1, v2, one, two)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::cube_roots]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.cube_roots
  (self : circuit.Attempts) : Result circuit.Attempts := do
  let i ← circuit.TRITS
  let i1 ← i * self.lanes
  let s ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← circuit.TRITS
  let i3 ← i2 * self.lanes
  let (v, s1) ←
    circuit.Attempts.cube_roots_loop0 { start := 0#usize, «end» := i3 }
      self.lanes self.opened self.void s
  let s2 := alloc.vec.Vec.deref s1
  let inverse_s ← field.inverses s2
  let scale ← field.inverse field.ROOT_MINUS_3
  let one ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
  let two ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.lanes
  let i4 ← circuit.TRITS
  let (v1, v2) ←
    circuit.Attempts.cube_roots_loop1 { start := 0#usize, «end» := i4 }
      self.view self.lanes self.over_s self.over_s2 inverse_s scale one two
  ok { self with over_s := v1, over_s2 := v2, void := v }

/-- [gyre_helped::circuit::all_same]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.all_same_loop0_loop0.body
  (picks : Slice Std.Usize) (k : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some s =>
    let i ← c * k
    let i1 ← i + s
    let i2 ← Slice.index_usize picks i1
    let i3 ← c * k
    let i4 ← Slice.index_usize picks i3
    if i2 != i4
    then ok (cont (iter1, false))
    else ok (cont (iter1, same))

/-- [gyre_helped::circuit::all_same]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.all_same_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize)
  (k : Std.Usize) (c : Std.Usize) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => circuit.all_same_loop0_loop0.body picks k c iter1
      same1)
    (iter, same)

/-- [gyre_helped::circuit::all_same]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.all_same_loop0.body
  (picks : Slice Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let same ←
      circuit.all_same_loop0_loop0 { start := 1#usize, «end» := k } picks k c
        true
    let out1 ← alloc.vec.Vec.push out same
    ok (cont (iter1, out1))

/-- [gyre_helped::circuit::all_same]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.all_same_loop0
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize)
  (k : Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => circuit.all_same_loop0.body picks k iter1 out1)
    (iter, out)

/-- [gyre_helped::circuit::all_same]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.all_same
  (picks : Slice Std.Usize) (k : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  let out := alloc.vec.Vec.with_capacity Bool n
  circuit.all_same_loop0 { start := 0#usize, «end» := n } picks k out

/-- [gyre_helped::circuit::copy_picks]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.copy_picks_loop.body
  (k : Std.Usize) (s : Std.Usize) (live : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some c =>
    let i ←
      if live < k
      then do
           let i1 ← c * k
           let i2 ← i1 + live
           Slice.index_usize picks i2
      else «from» + c
    let i1 ← c * k
    let i2 ← i1 + s
    let s1 ← Slice.update picks i2 i
    ok (cont (iter1, s1))

/-- [gyre_helped::circuit::copy_picks]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.copy_picks_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize)
  (k : Std.Usize) (s : Std.Usize) (live : Std.Usize) («from» : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, picks1) => circuit.copy_picks_loop.body k s live «from» iter1
      picks1)
    (iter, picks)

/-- [gyre_helped::circuit::copy_picks]:
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.copy_picks
  (picks : Slice Std.Usize) (k : Std.Usize) (s : Std.Usize) (live : Std.Usize)
  («from» : Std.Usize) (n : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  circuit.copy_picks_loop { start := 0#usize, «end» := n } picks k s live
    «from»

/-- [gyre_helped::circuit::pick_lane]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.pick_lane_loop0.body
  (pass : Slice Bool) (k : Std.Usize) (s : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (picks : Slice Std.Usize)
  (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    Std.Usize) ((Slice Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (picks, found))
  | some j =>
    if found < n
    then
      let i ← j * k
      let i1 ← i + s
      let b ← Slice.index_usize pass i1
      if b
      then
        let i2 ← found * k
        let i3 ← i2 + s
        let s1 ← Slice.update picks i3 j
        let found1 ← found + 1#usize
        ok (cont (iter1, s1, found1))
      else ok (cont (iter1, picks, found))
    else ok (cont (iter1, picks, found))

/-- [gyre_helped::circuit::pick_lane]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.pick_lane_loop0
  (iter : core.ops.range.Range Std.Usize) (pass : Slice Bool) (k : Std.Usize)
  (s : Std.Usize) (n : Std.Usize) (picks : Slice Std.Usize) (found : Std.Usize)
  :
  Result ((Slice Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, picks1, found1) => circuit.pick_lane_loop0.body pass k s n
      iter1 picks1 found1)
    (iter, picks, found)

/-- [gyre_helped::circuit::pick_lane]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.pick_lane_loop1.body
  (k : Std.Usize) (s : Std.Usize) (n : Std.Usize) (picks : Slice Std.Usize)
  (found : Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((Slice Std.Usize) × Std.Usize × Std.Usize) (Slice
    Std.Usize))
  := do
  if found < n
  then
    let i ← found * k
    let i1 ← i + s
    let s1 ← Slice.update picks i1 next
    let next1 ← next + 1#usize
    let found1 ← found + 1#usize
    ok (cont (s1, found1, next1))
  else ok (done picks)

/-- [gyre_helped::circuit::pick_lane]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.pick_lane_loop1
  (k : Std.Usize) (s : Std.Usize) (n : Std.Usize) (picks : Slice Std.Usize)
  (found : Std.Usize) (next : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (picks1, found1, next1) => circuit.pick_lane_loop1.body k s n picks1
      found1 next1)
    (picks, found, next)

/-- [gyre_helped::circuit::pick_lane]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.pick_lane
  (pass : Slice Bool) (k : Std.Usize) (s : Std.Usize) («from» : Std.Usize)
  (count : Std.Usize) (n : Std.Usize) (picks : Slice Std.Usize) :
  Result (Bool × (Slice Std.Usize))
  := do
  let i ← «from» + count
  let (picks1, found) ←
    circuit.pick_lane_loop0 { start := «from», «end» := i } pass k s n picks
      0#usize
  let picks2 ← circuit.pick_lane_loop1 k s n picks1 found «from»
  ok (decide (found = n), picks2)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.choose_loop0.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Bool)
  (pass : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, pass))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let v2 ←
      if i1 = 0#u32
      then
        do
        let i2 ← i % k
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            v1 i2
        ok (index_mut_back true)
      else ok v1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let b ← field.is_non_residue i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) pass
        i
    let pass1 := index_mut_back b
    ok (cont (iter1, v2, pass1))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.choose_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Bool)
  (pass : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v2, pass1) => circuit.Attempts.choose_loop0.body k v iter1 v2
      pass1)
    (iter, v1, pass)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.choose_loop1.body
  (k : Std.Usize) (pass : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some s =>
    let s1 := alloc.vec.Vec.deref pass
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← circuit.XI_CANDIDATES
    let (whole_xi, s3) ← circuit.pick_lane s1 k s 0#usize i key.N1 s2
    let s4 := alloc.vec.Vec.deref pass
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i1 ← circuit.XI_CANDIDATES
    let i2 ← circuit.R_CANDIDATES
    let (whole_r, s6) ← circuit.pick_lane s4 k s i1 i2 key.N2 s5
    if whole_xi
    then
      if whole_r
      then
        let v3 := deref_mut_back1 s6
        let v4 := deref_mut_back s3
        ok (cont (iter1, v4, v3, v2))
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            v2 s
        let v3 := index_mut_back true
        let v4 := deref_mut_back1 s6
        let v5 := deref_mut_back s3
        ok (cont (iter1, v5, v4, v3))
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v2
          s
      let v3 := index_mut_back true
      let v4 := deref_mut_back1 s6
      let v5 := deref_mut_back s3
      ok (cont (iter1, v5, v4, v3))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.choose_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Bool) (pass : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v3, v4, v5) => circuit.Attempts.choose_loop1.body k pass iter1
      v3 v4 v5)
    (iter, v, v1, v2)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.choose_loop2.body
  (k : Std.Usize) (v : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (live : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some s =>
    if live = k
    then
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v s
      if b
      then ok (cont (iter1, live))
      else ok (cont (iter1, s))
    else ok (cont (iter1, live))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.choose_loop2
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Bool) (live : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, live1) => circuit.Attempts.choose_loop2.body k v iter1 live1)
    (iter, live)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.choose_loop3.body
  (k : Std.Usize) (v : alloc.vec.Vec Bool) (live : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some s =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v s
    if b
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ← circuit.copy_picks s1 k s live 0#usize key.N1
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
      let i ← circuit.XI_CANDIDATES
      let s4 ← circuit.copy_picks s3 k s live i key.N2
      let v3 := deref_mut_back1 s4
      let v4 := deref_mut_back s2
      ok (cont (iter1, v4, v3))
    else ok (cont (iter1, v1, v2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.choose_loop3
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Bool) (live : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v3, v4) => circuit.Attempts.choose_loop3.body k v2 live iter1
      v3 v4)
    (iter, v, v1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::choose]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.choose
  (self : circuit.Attempts) : Result circuit.Attempts := do
  let i ← circuit.CANDIDATES
  let i1 ← i * self.lanes
  let pass ← alloc.vec.from_elem core.clone.CloneBool false i1
  let i2 ← circuit.CANDIDATES
  let i3 ← i2 * self.lanes
  let (v, pass1) ←
    circuit.Attempts.choose_loop0 { start := 0#usize, «end» := i3 } self.lanes
      self.opened self.void pass
  let (v1, v2, v3) ←
    circuit.Attempts.choose_loop1 { start := 0#usize, «end» := self.lanes }
      self.lanes self.pick_xi self.pick_r v pass1
  let live ←
    circuit.Attempts.choose_loop2 { start := 0#usize, «end» := self.lanes }
      self.lanes v3 self.lanes
  let (v4, v5) ←
    circuit.Attempts.choose_loop3 { start := 0#usize, «end» := self.lanes }
      self.lanes v1 v2 v3 live
  let s := alloc.vec.Vec.deref v4
  let v6 ← circuit.all_same s self.lanes key.N1
  let s1 := alloc.vec.Vec.deref v5
  let v7 ← circuit.all_same s1 self.lanes key.N2
  ok
    {
      self
        with
        pick_xi := v4, pick_r := v5, same_xi := v6, same_r := v7, void := v3
    }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::characters]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.characters_loop0_loop0.body
  (k : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (g : Std.Usize) (j : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, v3))
  | some s =>
    let i ← j * k
    let i1 ← i + s
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let v5 ←
      if v4 = 0#u32
      then
        do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            v3 s
        ok (index_mut_back true)
      else ok v3
    let i2 ← field.chi v4
    let i3 ← 3#usize * j
    let i4 ← i3 + g
    let i5 ← i4 * k
    let i6 ← i5 + s
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i6
    let i8 ← field.chi i7
    let sign1 ← mldsa.ring.mul i2 i8
    let i9 ← b * k
    let i10 ← i9 + s
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2
        i10
    let i12 ← mldsa.ring.mul sign1 i11
    let i13 ← field.neg i12
    let i14 ← b * k
    let i15 ← i14 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 i15
    let v6 := index_mut_back i13
    ok (cont (iter1, v6, v5))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::characters]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.characters_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Bool) (g : Std.Usize)
  (j : Std.Usize) (b : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v4, v5) => circuit.Attempts.characters_loop0_loop0.body k v v2
      g j b iter1 v4 v5)
    (iter, v1, v3)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::characters]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.characters_loop0.body
  (v : shows.View) (k : Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v3, v4, v5))
  | some j =>
    let i ← 3#usize * j
    let i1 ← circuit.TEST_BITS
    let i2 ← i1 + i
    let b ← i2 + g
    let (v6, v7) ←
      circuit.Attempts.characters_loop0_loop0 { start := 0#usize, «end» := k }
        k v1 v3 v2 v5 g j b
    let i3 ← b * k
    let i4 ← b + 1#usize
    let i5 ← i4 * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v6 { start := i3, «end» := i5 }
    let i6 ← shows.View.at v s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v4 b
    let v8 := index_mut_back i6
    ok (cont (iter1, v6, v8, v7))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::characters]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.characters_loop0
  (iter : core.ops.range.Range Std.Usize) (v : shows.View) (k : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Bool) (g : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Bool))
  := do
  loop
    (fun (iter1, v6, v7, v8) => circuit.Attempts.characters_loop0.body v k v1
      v4 g iter1 v6 v7 v8)
    (iter, v2, v3, v5)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::characters]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.characters
  (self : circuit.Attempts) (g : Std.Usize) : Result circuit.Attempts := do
  let (v, v1, v2) ←
    circuit.Attempts.characters_loop0 { start := 0#usize, «end» := key.N2 }
      self.view self.lanes self.opened self.delta self.delta_point self.root
      self.void g
  ok { self with delta := v, delta_point := v1, void := v2 }

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::settle]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.settle_loop.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 i
    let v2 := index_mut_back i1
    ok (cont (iter1, v2))

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::settle]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.settle_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v2) => circuit.Attempts.settle_loop.body v iter1 v2)
    (iter, v1)

/-- [gyre_helped::circuit::{gyre_helped::circuit::Attempts}::settle]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.settle
  (self : circuit.Attempts) : Result circuit.Attempts := do
  if self.round = circuit.SQUARES
  then
    let self1 ← circuit.Attempts.roots self
    let i ← self1.round + 1#usize
    ok { self1 with round := i }
  else
    if self.round = circuit.CUBES
    then
      let self1 ← circuit.Attempts.cube_roots self
      let i ← self1.round + 1#usize
      ok { self1 with round := i }
    else
      if self.round = circuit.RANGE
      then
        let self1 ← circuit.Attempts.choose self
        let i ← self1.round + 1#usize
        ok { self1 with round := i }
      else
        if self.round = circuit.OPEN_D
        then
          let i ← key.N2 * self.lanes
          let v ←
            circuit.Attempts.settle_loop { start := 0#usize, «end» := i }
              self.opened self.d
          let i1 ← self.round + 1#usize
          ok { self with round := i1, d := v }
        else
          let self1 ←
            if self.round > circuit.OPEN_D
            then
              if self.round < circuit.DIGITS
              then
                do
                let i ← self.round - circuit.FORMS
                let i1 ← i % 2#usize
                if i1 = 1#usize
                then
                  let i2 ← self.round - circuit.FORMS
                  let i3 ← i2 / 2#usize
                  circuit.Attempts.characters self i3
                else ok self
              else ok self
            else ok self
          let i ← self1.round + 1#usize
          ok { self1 with round := i }

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v s
    let v1 := index_mut_back true
    ok (cont (iter1, v1))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0.body iter1 v1)
    (iter, v)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop body 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v s
    let v1 := index_mut_back true
    ok (cont (iter1, v1))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop 2:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop body 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts)
    circuit.Attempts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let dest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Dest)
        self.dests i
    let o1 ← circuit.Attempts.opened_index dest
    let opens := core.option.Option.is_some o1
    let o2 ← Slice.index_usize outs i
    let self1 ←
      match o2 with
      | shows.Out.Kept p => circuit.Attempts.store self dest p
      | shows.Out.Opened lanes _ =>
        let s := alloc.vec.Vec.deref lanes
        circuit.Attempts.open self dest s
    let o3 ← Slice.index_usize outs i
    let b : Bool ←
      match o3 with
      | shows.Out.Kept _ => ok false
      | shows.Out.Opened _ _ => ok true
    if opens != b
    then
      let v ←
        circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0
          { start := 0#usize, «end» := self1.lanes } self1.void
      ok (cont (iter1, { self1 with void := v }))
    else ok (cont (iter1, self1))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop 1:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (outs : Slice shows.Out) :
  Result circuit.Attempts
  := do
  loop
    (fun (iter1, self1) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1.body outs iter1
      self1)
    (iter, self)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop body 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v s
    let v1 := index_mut_back true
    ok (cont (iter1, v1))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop 4:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop body 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Attempts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempts)
    circuit.Attempts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let dest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Dest)
        self.dests i
    let o1 ← circuit.Attempts.opened_index dest
    let opens := core.option.Option.is_some o1
    let o2 ← Slice.index_usize outs i
    let self1 ←
      match o2 with
      | shows.Out.Kept p => circuit.Attempts.store self dest p
      | shows.Out.Opened lanes _ =>
        let s := alloc.vec.Vec.deref lanes
        circuit.Attempts.open self dest s
    let o3 ← Slice.index_usize outs i
    let b : Bool ←
      match o3 with
      | shows.Out.Kept _ => ok false
      | shows.Out.Opened _ _ => ok true
    if opens != b
    then
      let v ←
        circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0
          { start := 0#usize, «end» := self1.lanes } self1.void
      ok (cont (iter1, { self1 with void := v }))
    else ok (cont (iter1, self1))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]: loop 3:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempts)
  (outs : Slice shows.Out) :
  Result circuit.Attempts
  := do
  loop
    (fun (iter1, self1) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body outs iter1
      self1)
    (iter, self)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::take]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.take
  (self : circuit.Attempts) (outs : Slice shows.Out) :
  Result circuit.Attempts
  := do
  if self.round >= circuit.DONE
  then ok self
  else
    let i := Slice.len outs
    let i1 := alloc.vec.Vec.len self.dests
    if i != i1
    then
      let v ←
        circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0
          { start := 0#usize, «end» := self.lanes } self.void
      let i2 := Slice.len outs
      let i3 := alloc.vec.Vec.len self.dests
      let n ←
        if i2 < i3
        then ok (Slice.len outs)
        else ok (alloc.vec.Vec.len self.dests)
      let self1 ←
        circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1
          { start := 0#usize, «end» := n } { self with void := v } outs
      circuit.Attempts.settle self1
    else
      let i2 := Slice.len outs
      let i3 := alloc.vec.Vec.len self.dests
      let n ←
        if i2 < i3
        then ok (Slice.len outs)
        else ok (alloc.vec.Vec.len self.dests)
      let self1 ←
        circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2
          { start := 0#usize, «end» := n } self outs
      circuit.Attempts.settle self1

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::ask]: loop body 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body
  (self : circuit.Attempts) (fresh : shows.Fresh)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow (circuit.Attempts × shows.Fresh × (alloc.vec.Vec
    shows.Show)) ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh))
  := do
  let b ← alloc.vec.Vec.is_empty Global shows1
  if b
  then
    if self.round < circuit.DONE
    then
      if self.lanes > 0#usize
      then
        let (shows2, self1, fresh1) ←
          circuit.Attempts.build
            { self with dests := (alloc.vec.Vec.new circuit.Dest) } fresh
        let b1 ← alloc.vec.Vec.is_empty Global shows2
        if b1
        then
          let self2 ← circuit.Attempts.settle self1
          ok (cont (self2, fresh1, shows2))
        else ok (cont (self1, fresh1, shows2))
      else ok (done (shows1, self, fresh))
    else ok (done (shows1, self, fresh))
  else ok (done (shows1, self, fresh))

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::ask]: loop 0:
    Source: 'gyre-helped/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop
  (self : circuit.Attempts) (fresh : shows.Fresh)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh)
  := do
  loop
    (fun (self1, fresh1, shows2) =>
      circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body self1 fresh1
      shows2)
    (self, fresh, shows1)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::ask]:
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask
  (self : circuit.Attempts) (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × circuit.Attempts × shows.Fresh)
  := do
  circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop self fresh
    (alloc.vec.Vec.new shows.Show)

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::shows]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.shows
  (self : circuit.Attempts) : Result (Array Std.Usize 2#usize) := do
  let sums ←
    if self.lanes = 1#usize
    then ok 0#usize
    else
      do
      let i ← circuit.CANDIDATES
      let i1 ← 2#usize * i
      let i2 ← 2#usize * key.N1
      let i3 ← i1 + i2
      let i4 ← i3 + key.N2
      let i5 ← circuit.TESTS
      let i6 ← i4 + i5
      i6 + key.N2
  let i ← circuit.TESTS
  let i1 ← 2#usize * i
  let i2 ← circuit.TRITS
  let i3 ← i2 + i1
  let i4 ← circuit.CANDIDATES
  let i5 ← 2#usize * i4
  let i6 ← i3 + i5
  let i7 ← i6 + sums
  let i8 ← circuit.BITS
  let i9 ← circuit.TRITS
  let i10 ← i8 + i9
  let i11 ← circuit.CANDIDATES
  let i12 ← i10 + i11
  let i13 ← i12 + key.N2
  let i14 ← circuit.TESTS
  let i15 ← i13 + i14
  ok (Array.make 2#usize [ i7, i15 ])

/-- [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}::fresh]:
    Source: 'gyre-helped/src/circuit.rs' -/
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram.fresh
  (self : circuit.Attempts) : Result Std.Usize := do
  let i ← circuit.BITS
  let i1 ← circuit.TRITS
  let i2 ← i + i1
  let i3 ← circuit.CANDIDATES
  let i4 ← i2 + i3
  let i5 ← circuit.TESTS
  i4 + i5

/-- Trait implementation: [gyre_helped::circuit::{impl gyre_helped::shows::Program for gyre_helped::circuit::Attempts}]
    Source: 'gyre-helped/src/circuit.rs' -/
@[reducible]
def _root_.gyre_helped.circuit.Attempts.Insts.Gyre_helpedShowsProgram : shows.Program
  circuit.Attempts := {
  fresh := circuit.Attempts.Insts.Gyre_helpedShowsProgram.fresh
  shows := circuit.Attempts.Insts.Gyre_helpedShowsProgram.shows
  ask := circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask
  take := circuit.Attempts.Insts.Gyre_helpedShowsProgram.take
}

end gyre_helped
