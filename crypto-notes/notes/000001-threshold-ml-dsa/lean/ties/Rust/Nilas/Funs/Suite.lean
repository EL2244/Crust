-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::suite::L]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.L : Std.Usize := 5#usize

/-- [nilas::suite::K]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.K : Std.Usize := 6#usize

/-- [nilas::suite::ROOT_FACTOR]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.ROOT_FACTOR : Result Std.U64 := 147#u64 * 128#u64

/-- [nilas::suite::SLACK]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.SLACK : Std.U64 := 25#u64

/-- [nilas::suite::OTHER_VOUCH]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.OTHER_VOUCH : Array Std.U8 14#usize :=
  Array.make 14#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 56#u8, 55#u8, 47#u8, 118#u8,
    111#u8, 117#u8, 99#u8, 104#u8
    ]

/-- [nilas::suite::VOUCH]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.VOUCH : Array Std.U8 11#usize :=
  Array.make 11#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 118#u8, 111#u8, 117#u8,
    99#u8, 104#u8
    ]

/-- [nilas::suite::PK_LEN]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.PK_LEN : Std.Usize := 1952#usize

/-- [nilas::suite::SET]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [nilas::suite::TAU]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.TAU : Std.Usize := 49#usize

/-- [nilas::suite::HASH]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.HASH : Std.Usize := 48#usize

/-- [nilas::suite::KEY]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.KEY : Array Std.U8 9#usize :=
  Array.make 9#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 107#u8, 101#u8, 121#u8
    ]

/-- [nilas::suite::TURN]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.TURN : Array Std.U8 10#usize :=
  Array.make 10#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 116#u8, 117#u8, 114#u8,
    110#u8
    ]

/-- [nilas::suite::SHARE]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.SHARE : Array Std.U8 11#usize :=
  Array.make 11#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 115#u8, 104#u8, 97#u8,
    114#u8, 101#u8
    ]

/-- [nilas::suite::NONCE]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.NONCE : Array Std.U8 11#usize :=
  Array.make 11#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 110#u8, 111#u8, 110#u8,
    99#u8, 101#u8
    ]

/-- [nilas::suite::RETIRE_BELOW]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.RETIRE_BELOW : Std.U32 := 450#u32

/-- [nilas::suite::WORST]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.WORST : Std.U64 := 2402#u64

/-- [nilas::suite::SPIN]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.SPIN : Array Std.U8 10#usize :=
  Array.make 10#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 115#u8, 112#u8, 105#u8,
    110#u8
    ]

/-- [nilas::suite::SIG_LEN]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas.suite.SIG_LEN : Std.Usize := 3309#usize

/-- [nilas::suite::LIST]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.LIST : Array Std.U8 10#usize :=
  Array.make 10#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 108#u8, 105#u8, 115#u8,
    116#u8
    ]

/-- [nilas::suite::RHO]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.RHO : Array Std.U8 9#usize :=
  Array.make 9#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 114#u8, 104#u8, 111#u8
    ]

/-- [nilas::suite::ROWS]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.ROWS : Array params.Row 7#usize :=
  Array.make 7#usize [
    {
      t_max := 3#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 5#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 949#i32, 0#i32 ]),
      y2 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 277#i32, 0#i32, 0#i32 ]),
      w_bits := 9#u32,
      z_bits := 18#u32,
      budget := 227400#u32,
      cap := 4640#u32,
      radius := 46818#u32,
      z_sup := 130955#u32,
      z_poly := 304752#u32,
      e_sup := 62205#u32,
      e_norm := 276280#u32,
      v0 := 35304265#u32,
      vs := 4260#u32
    },
    {
      t_max := 5#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 5#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 949#i32, 0#i32 ]),
      y2 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 277#i32, 0#i32, 0#i32 ]),
      w_bits := 10#u32,
      z_bits := 18#u32,
      budget := 227400#u32,
      cap := 4640#u32,
      radius := 46030#u32,
      z_sup := 130955#u32,
      z_poly := 304752#u32,
      e_sup := 45219#u32,
      e_norm := 200888#u32,
      v0 := 18557069#u32,
      vs := 4260#u32
    },
    {
      t_max := 9#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 5#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 949#i32, 0#i32 ]),
      y2 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 277#i32, 0#i32, 0#i32 ]),
      w_bits := 11#u32,
      z_bits := 18#u32,
      budget := 227400#u32,
      cap := 4640#u32,
      radius := 48312#u32,
      z_sup := 130955#u32,
      z_poly := 304752#u32,
      e_sup := 39857#u32,
      e_norm := 177089#u32,
      v0 := 14369588#u32,
      vs := 4260#u32
    },
    {
      t_max := 17#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 4#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 631#i32, 0#i32 ]),
      y2 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 195#i32, 0#i32, 0#i32 ]),
      w_bits := 11#u32,
      z_bits := 18#u32,
      budget := 115500#u32,
      cap := 2357#u32,
      radius := 48762#u32,
      z_sup := 93513#u32,
      z_poly := 217625#u32,
      e_sup := 29829#u32,
      e_norm := 132575#u32,
      v0 := 8028325#u32,
      vs := 2786#u32
    },
    {
      t_max := 33#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 3#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 363#i32, 0#i32 ]),
      y2 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 133#i32, 0#i32, 0#i32 ]),
      w_bits := 12#u32,
      z_bits := 17#u32,
      budget := 56400#u32,
      cap := 1151#u32,
      radius := 47824#u32,
      z_sup := 65488#u32,
      z_poly := 152423#u32,
      e_sup := 20161#u32,
      e_norm := 89663#u32,
      v0 := 3649264#u32,
      vs := 1639#u32
    },
    {
      t_max := 67#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 3#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 0#i32, 0#i32 ]),
      y2 := (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 85#i32, 0#i32, 0#i32 ]),
      w_bits := 12#u32,
      z_bits := 17#u32,
      budget := 27100#u32,
      cap := 553#u32,
      radius := 48537#u32,
      z_sup := 45657#u32,
      z_poly := 106325#u32,
      e_sup := 14821#u32,
      e_norm := 65996#u32,
      v0 := 1934842#u32,
      vs := 1639#u32
    },
    {
      t_max := 128#usize,
      s1 := (Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      s2 := (Array.make 6#usize [ 1#i32, 2#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]),
      y1 :=
        (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 243#i32, 0#i32, 0#i32 ]),
      y2 := (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 51#i32, 0#i32, 0#i32 ]),
      w_bits := 13#u32,
      z_bits := 16#u32,
      budget := 13600#u32,
      cap := 277#u32,
      radius := 47776#u32,
      z_sup := 32707#u32,
      z_poly := 76345#u32,
      e_sup := 10207#u32,
      e_norm := 45497#u32,
      v0 := 915272#u32,
      vs := 820#u32
    }
    ]

/-- [nilas::suite::DRAW_SHARE]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.DRAW_SHARE : Array Std.U8 16#usize :=
  Array.make 16#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 100#u8, 114#u8, 97#u8,
    119#u8, 45#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8
    ]

/-- [nilas::suite::DRAW_NONCE]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas.suite.DRAW_NONCE : Array Std.U8 16#usize :=
  Array.make 16#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 47#u8, 100#u8, 114#u8, 97#u8,
    119#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
    ]

end nilas
