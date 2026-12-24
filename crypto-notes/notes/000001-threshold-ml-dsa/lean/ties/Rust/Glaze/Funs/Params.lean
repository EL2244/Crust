-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Fixed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::params::Q]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.Q : Std.I64 := 8380417#i64

/-- [glaze::params::{glaze::params::Format}::set]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.set (self : params.Format) : Result mldsa.params.Set := do
  match self with
  | params.Format.MlDsa65 => ok mldsa.params.Set.MlDsa65
  | params.Format.MlDsa87 => ok mldsa.params.Set.MlDsa87

/-- [glaze::params::{glaze::params::Format}::l]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.l (self : params.Format) : Result Std.Usize := do
  let s ← params.Format.set self
  let p ← mldsa.params.Set.params s
  ok p.l

/-- [glaze::params::{glaze::params::Format}::spread_hundredths]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.spread_hundredths
  (self : params.Format) : Result Std.I64 := do
  match self with
  | params.Format.MlDsa65 => ok 4476#i64
  | params.Format.MlDsa87 => ok 5490#i64

/-- [glaze::params::{glaze::params::Format}::tau]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.tau (self : params.Format) : Result Std.Usize := do
  let s ← params.Format.set self
  let p ← mldsa.params.Set.params s
  ok p.tau

/-- [glaze::params::{glaze::params::Format}::k]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.k (self : params.Format) : Result Std.Usize := do
  let s ← params.Format.set self
  let p ← mldsa.params.Set.params s
  ok p.k

/-- [glaze::params::{glaze::params::Format}::omega]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.omega (self : params.Format) : Result Std.Usize := do
  let s ← params.Format.set self
  let p ← mldsa.params.Set.params s
  ok p.omega

/-- [glaze::params::{glaze::params::Format}::beta]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.beta (self : params.Format) : Result Std.I64 := do
  let s ← params.Format.set self
  let p ← mldsa.params.Set.params s
  ok (UScalar.hcast .I64 p.beta)

/-- [glaze::params::UNITS_PER_LN2]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.UNITS_PER_LN2 : Result Std.U64 := 3#u64 <<< 37#i32

/-- [glaze::params::units_of_nats]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.units_of_nats (x : Std.I128) : Result Std.I64 := do
  let i ← params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I128 i)
  let i2 ← i1 * 2#i128
  let u ← fixed.mul_div x i2 fixed.LN2
  let i3 ← lift (IScalar.cast_fromBool .I128 (u > 0#i128))
  let i4 ← u + i3
  let i5 ← lift (IScalar.cast_fromBool .I128 (u < 0#i128))
  let i6 ← i4 - i5
  let i7 ← i6 / 2#i128
  ok (IScalar.cast .I64 i7)

/-- [glaze::params::{glaze::params::Row}::centred]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Row.centred (self : params.Row) : Result Bool := do
  ok (self.dev0 != 0#i64)

/-- [glaze::params::WINDOW_HUNDREDTHS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.WINDOW_HUNDREDTHS : Std.I64 := 350#i64

/-- [glaze::params::SLACK_UNITS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.SLACK_UNITS : Result Std.I64 := do
  let i ← 4#i64 * 99514690#i64
  1743392200#i64 + i

/-- [glaze::params::CUT]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.CUT : Std.I64 := 531441#i64

/-- [glaze::params::LN2_WIDE]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.LN2_WIDE : Std.I128 := 58966440806378323534486035691038621100#i128

/-- [glaze::params::derive]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.derive (r : params.Row) : Result params.Derived := do
  let i ← 702#i64 * r.b
  let i1 ← i + 99999#i64
  let m0 ← i1 / 100000#i64
  let i2 ← params.CUT * 6#i64
  let i3 ← lift (IScalar.cast .I128 i2)
  let i4 ← fixed.ONE
  let i5 ← i3 * i4
  let i6 ← lift (IScalar.cast .I128 m0)
  let i7 ← i6 * fixed.LN2
  let scale ← fixed.div i5 i7
  let i8 ← lift (IScalar.cast .I128 r.b)
  let i9 ← fixed.ONE
  let i10 ← i8 * i9
  let i11 ← i10 / 10000#i128
  let i12 ← fixed.mul scale i11
  let b ← i12 >>> fixed.FRAC
  let b1 ← lift (IScalar.cast .I64 b)
  let i13 ← lift (IScalar.cast .I128 b1)
  let i14 ← fixed.ONE
  let i15 ← i13 * i14
  let bq ← fixed.div i15 scale
  let i16 ← fixed.mul bq bq
  let half_b2 ← i16 / 2#i128
  let t ← lift (UScalar.hcast .I64 r.signers)
  let i17 ← params.Q - 1#i64
  let cell ← i17 >>> r.cell_bits
  let i18 ← r.dev2 * r.dev2
  let i19 ← i18 * 12#i64
  let i20 ← t * cell
  let i21 ← i20 * cell
  let i22 ← i19 - i21
  let i23 ← 12#i64 * t
  let b2 ← params.Row.centred r
  let (i24, i25) ←
    if b2
    then
      do
      let i26 ← r.dev0 * r.dev0
      let i27 ← i26 * 12#i64
      let i28 ← t * cell
      let i29 ← i28 * cell
      let i30 ← i27 - i29
      let i31 ← 12#i64 * t
      ok (i30, i31)
    else ok (i22, i23)
  let i26 ← lift (IScalar.cast .I128 m0)
  let i27 ← params.CUT * 6#i64
  let i28 ← lift (IScalar.cast .I128 i27)
  let i29 ← fixed.mul_div params.LN2_WIDE i26 i28
  let i30 ← params.units_of_nats half_b2
  let i31 ← lift (IScalar.cast .I128 r.level)
  let i32 ← fixed.ONE
  let i33 ← i31 * i32
  let i34 ← i33 / 1000#i128
  let i35 ← params.units_of_nats i34
  let i36 ← lift (IScalar.cast .I128 params.WINDOW_HUNDREDTHS)
  let i37 ← fixed.ONE
  let i38 ← i36 * i37
  let i39 ← i38 / 100#i128
  let i40 ← params.units_of_nats i39
  let i41 ← r.dev1 * r.dev1
  let i42 ← params.SLACK_UNITS
  ok
    {
      format := r.format,
      cell,
      cell_bits := r.cell_bits,
      m0,
      scale,
      inverse_scale := i29,
      b := b1,
      half_b2,
      half_b2_units := i30,
      level := i35,
      window := i40,
      slack := i42,
      var1 := (i41, t),
      var2 := (i22, i23),
      var0 := (i24, i25)
    }

/-- [glaze::params::P]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.P : Result Std.U64 := do
  let i ← 240#u64 * 8380417#u64
  let i1 ← i * 8192#u64
  i1 + 1#u64

/-- [glaze::params::{impl core::cmp::PartialEq<glaze::params::Format> for glaze::params::Format}::eq]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq
  (self : params.Format) (other : params.Format) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze::params::{impl core::cmp::PartialEq<glaze::params::Format> for glaze::params::Format}]
    Source: 'glaze/core/src/params.rs' -/
@[reducible]
impl_def params.Format.Insts.CoreCmpPartialEqFormat : core.cmp.PartialEq
  params.Format params.Format := {
  eq := params.Format.Insts.CoreCmpPartialEqFormat.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Format.Insts.CoreCmpPartialEqFormat
}

/-- [glaze::params::WIDTHS_RIME_87]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.WIDTHS_RIME_87 : Array Std.I64 2#usize :=
  Array.make 2#usize [ 1000#i64, 663#i64 ]

/-- [glaze::params::WIDTHS_ONE_87]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.WIDTHS_ONE_87 : Array Std.I64 2#usize :=
  Array.repeat 2#usize 1000#i64

/-- [glaze::params::WIDTHS_65]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.WIDTHS_65 : Array Std.I64 2#usize :=
  Array.make 2#usize [ 7200#i64, 1475#i64 ]

/-- [glaze::params::{glaze::params::Format}::smoothing]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Format.smoothing (self : params.Format) : Result Std.I64 := do
  match self with
  | params.Format.MlDsa65 => ok 1183#i64
  | params.Format.MlDsa87 => ok 941#i64

/-- [glaze::params::INVERSE_BITS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.INVERSE_BITS : Std.U32 := 126#u32

/-- [glaze::params::DIRECTION_BITS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.DIRECTION_BITS : Std.U32 := 12#u32

/-- [glaze::params::UNITS_PER_NAT]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.UNITS_PER_NAT : Std.I128 :=
  719126489148627781855033222098769391#i128

/-- [glaze::params::NAT_BITS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.NAT_BITS : Std.U32 := 80#u32

/-- [glaze::params::RADIUS_BITS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.RADIUS_BITS : Std.U32 := 10#u32

/-- [glaze::params::DITHER_LOG2]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze.params.DITHER_LOG2 : Std.U32 := 14#u32

/-- [glaze::params::row65]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.row65
  (t : Std.Usize) (n : Std.Usize) (dev1 : Std.I64) (dev2 : Std.I64)
  (b : Std.I64) (level : Std.I64) (chain : Std.Usize) (per_block : Std.Usize) :
  Result params.Row
  := do
  let i ← b * 10#i64
  let i1 ← level * 10#i64
  ok
    {
      format := params.Format.MlDsa65,
      t,
      n,
      signers := t,
      widths := params.WIDTHS_65,
      dev1,
      dev2,
      b := i,
      level := i1,
      chain,
      cell_bits := 10#u32,
      per_block,
      number := 0#u8,
      dev0 := 0#i64,
      bar := 0#i64
    }

/-- [glaze::params::row65_cells11]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.row65_cells11
  (t : Std.Usize) (n : Std.Usize) (signers : Std.Usize) (dev1 : Std.I64)
  (dev2 : Std.I64) (b : Std.I64) (level : Std.I64) (chain : Std.Usize)
  (per_block : Std.Usize) :
  Result params.Row
  := do
  ok
    {
      format := params.Format.MlDsa65,
      t,
      n,
      signers,
      widths := params.WIDTHS_65,
      dev1,
      dev2,
      b,
      level,
      chain,
      cell_bits := 11#u32,
      per_block,
      number := 0#u8,
      dev0 := 0#i64,
      bar := 0#i64
    }

/-- [glaze::params::row87]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.row87
  (widths : Array Std.I64 2#usize) (t : Std.Usize) (n : Std.Usize)
  (signers : Std.Usize) (dev1 : Std.I64) (dev2 : Std.I64) (b : Std.I64)
  (level : Std.I64) (chain : Std.Usize) (per_block : Std.Usize) :
  Result params.Row
  := do
  ok
    {
      format := params.Format.MlDsa87,
      t,
      n,
      signers,
      widths,
      dev1,
      dev2,
      b,
      level,
      chain,
      cell_bits := 11#u32,
      per_block,
      number := 0#u8,
      dev0 := 0#i64,
      bar := 0#i64
    }

/-- [glaze::params::ROWS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.ROWS : Result (Array params.Row 12#usize) := do
  let r ←
    params.row65 5#usize 7#usize 115000#i64 20250#i64 91#i64 200#i64 12#usize
      8#usize
  let r1 ←
    params.row65 6#usize 9#usize 117500#i64 20750#i64 103#i64 244#i64 13#usize
      12#usize
  let r2 ←
    params.row65 7#usize 10#usize 120000#i64 21250#i64 110#i64 279#i64 14#usize
      18#usize
  let r3 ←
    params.row65 8#usize 12#usize 122500#i64 22000#i64 119#i64 321#i64 15#usize
      28#usize
  let r4 ←
    params.row65 9#usize 13#usize 125000#i64 22500#i64 125#i64 356#i64 16#usize
      41#usize
  let r5 ←
    params.row65 11#usize 15#usize 127500#i64 23500#i64 136#i64 426#i64
      18#usize 90#usize
  let r6 ←
    params.row65 13#usize 19#usize 132500#i64 24250#i64 152#i64 515#i64
      21#usize 249#usize
  let r7 ←
    params.row65 14#usize 20#usize 132500#i64 24750#i64 157#i64 552#i64
      22#usize 375#usize
  let r8 ←
    params.row65 8#usize 8#usize 115000#i64 20500#i64 89#i64 241#i64 13#usize
      12#usize
  let r9 ←
    params.row65 12#usize 12#usize 122500#i64 22000#i64 104#i64 342#i64
      16#usize 35#usize
  let r10 ←
    params.row65 16#usize 16#usize 127500#i64 23250#i64 116#i64 439#i64
      19#usize 100#usize
  let r11 ←
    params.row65 20#usize 20#usize 130000#i64 24500#i64 126#i64 531#i64
      21#usize 296#usize
  ok (Array.make 12#usize [ r, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11 ])

/-- [glaze::params::ROWS_87]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.ROWS_87 : Result (Array params.Row 12#usize) := do
  let r ←
    params.row87 params.WIDTHS_RIME_87 5#usize 5#usize 5#usize 105000#i64
      18500#i64 388#i64 856#i64 9#usize 3#usize
  let r1 ←
    params.row87 params.WIDTHS_RIME_87 8#usize 8#usize 8#usize 105000#i64
      19000#i64 468#i64 1280#i64 10#usize 4#usize
  let r2 ←
    params.row87 params.WIDTHS_RIME_87 17#usize 17#usize 17#usize 110000#i64
      20750#i64 619#i64 2456#i64 13#usize 13#usize
  let r3 ←
    params.row87 params.WIDTHS_RIME_87 5#usize 7#usize 5#usize 105000#i64
      19250#i64 473#i64 1041#i64 9#usize 3#usize
  let r4 ←
    params.row87 params.WIDTHS_RIME_87 5#usize 7#usize 6#usize 105000#i64
      18500#i64 393#i64 941#i64 9#usize 3#usize
  let r5 ←
    params.row87 params.WIDTHS_RIME_87 5#usize 7#usize 7#usize 105000#i64
      18250#i64 354#i64 913#i64 9#usize 3#usize
  let r6 ←
    params.row87 params.WIDTHS_RIME_87 13#usize 19#usize 13#usize 112500#i64
      21250#i64 808#i64 2781#i64 14#usize 18#usize
  let r7 ←
    params.row87 params.WIDTHS_RIME_87 13#usize 19#usize 19#usize 105000#i64
      19500#i64 466#i64 1975#i64 12#usize 8#usize
  let r8 ←
    params.row87 params.WIDTHS_RIME_87 17#usize 25#usize 17#usize 120000#i64
      22750#i64 908#i64 3565#i64 16#usize 47#usize
  let r9 ←
    params.row87 params.WIDTHS_RIME_87 17#usize 25#usize 25#usize 107500#i64
      20250#i64 496#i64 2418#i64 13#usize 12#usize
  let r10 ←
    params.row87 params.WIDTHS_ONE_87 13#usize 19#usize 13#usize 115000#i64
      22750#i64 1115#i64 3812#i64 17#usize 59#usize
  let r11 ←
    params.row87 params.WIDTHS_ONE_87 17#usize 25#usize 17#usize 120000#i64
      23750#i64 1287#i64 5006#i64 20#usize 228#usize
  ok (Array.make 12#usize [ r, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11 ])

/-- [glaze::params::ROWS_65_GROUPS]
    Source: 'glaze/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze.params.ROWS_65_GROUPS : Result (Array params.Row 7#usize) := do
  let r ←
    params.row65_cells11 5#usize 7#usize 5#usize 120000#i64 21000#i64 862#i64
      1890#i64 12#usize 7#usize
  let r1 ←
    params.row65_cells11 5#usize 7#usize 6#usize 117500#i64 20500#i64 690#i64
      1642#i64 11#usize 6#usize
  let r2 ←
    params.row65_cells11 5#usize 7#usize 7#usize 115000#i64 20250#i64 613#i64
      1567#i64 11#usize 5#usize
  let r3 ←
    params.row65_cells11 13#usize 19#usize 13#usize 130000#i64 23500#i64
      1515#i64 5141#i64 21#usize 222#usize
  let r4 ←
    params.row65_cells11 13#usize 19#usize 19#usize 120000#i64 21250#i64
      858#i64 3569#i64 16#usize 39#usize
  let r5 ←
    params.row65_cells11 17#usize 25#usize 18#usize 132500#i64 24000#i64
      1399#i64 5583#i64 22#usize 372#usize
  let r6 ←
    params.row65_cells11 17#usize 25#usize 25#usize 122500#i64 22000#i64
      931#i64 4435#i64 19#usize 95#usize
  ok (Array.make 7#usize [ r, r1, r2, r3, r4, r5, r6 ])

end glaze
