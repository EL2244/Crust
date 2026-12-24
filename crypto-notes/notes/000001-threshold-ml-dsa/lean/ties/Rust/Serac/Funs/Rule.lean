-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::rule::GAMMA]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.GAMMA : Result Std.U64 := 1#u64 <<< 26#i32

/-- [serac::rule::WRAP]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.WRAP : Result Std.U64 := 1#u64 <<< 12#i32

/-- [serac::rule::PADS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.PADS : Result Std.U64 := 1#u64 <<< 2#i32

/-- [serac::rule::HANDS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.HANDS : Result Std.U64 := 1#u64 <<< 22#i32

/-- [serac::rule::NOISE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.NOISE : Result Std.U64 := 1#u64 <<< 25#i32

/-- [serac::rule::SIGN]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.SIGN : Result Std.U64 := 1#u64 <<< 27#i32

/-- [serac::rule::SPEND]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.SPEND : Result Std.U64 := 1#u64 <<< 5#i32

/-- [serac::rule::MESSAGE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.MESSAGE : Result Std.U64 := 1#u64 <<< 24#i32

/-- [serac::rule::KIT_NAME]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.KIT_NAME : Result Std.U64 := 1#u64 <<< 4#i32

/-- [serac::rule::SEALS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.SEALS : Result Std.U64 := 1#u64 <<< 29#i32

/-- [serac::rule::ADMITTED]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.ADMITTED : Result Std.U64 := 1#u64 <<< 1#i32

/-- [serac::rule::MARGIN]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.MARGIN : Std.U64 := 1#u64

/-- [serac::rule::VIEW]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.VIEW : Result Std.U64 := 1#u64 <<< 3#i32

/-- [serac::rule::CLOSE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.CLOSE : Result Std.U64 := 1#u64 <<< 20#i32

/-- [serac::rule::KEY_TEST]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.KEY_TEST : Result Std.U64 := 1#u64 <<< 48#i32

/-- [serac::rule::STAGE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.STAGE : Result Std.U64 := 1#u64 <<< 7#i32

/-- [serac::rule::SETS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.SETS : Result Std.U64 := 1#u64 <<< 6#i32

/-- [serac::rule::NAMED]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.NAMED : Result Std.U64 := 1#u64 <<< 30#i32

/-- [serac::rule::LOCK]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.LOCK : Result Std.U64 := 1#u64 <<< 8#i32

/-- [serac::rule::DROP_AT_FAIL]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.DROP_AT_FAIL : Result Std.U64 := 1#u64 <<< 9#i32

/-- [serac::rule::TRUE_VOIDS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.TRUE_VOIDS : Result Std.U64 := 1#u64 <<< 21#i32

/-- [serac::rule::VOID]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.VOID : Result Std.U64 := 1#u64 <<< 10#i32

/-- [serac::rule::PADS_GO_ON]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.PADS_GO_ON : Result Std.U64 := 1#u64 <<< 13#i32

/-- [serac::rule::BLINDS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.BLINDS : Result Std.U64 := 1#u64 <<< 23#i32

/-- [serac::rule::TEST_WIRE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.TEST_WIRE : Result Std.U64 := 1#u64 <<< 17#i32

/-- [serac::rule::MASK_WIRE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.MASK_WIRE : Result Std.U64 := 1#u64 <<< 16#i32

/-- [serac::rule::LOW_WIRE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.LOW_WIRE : Result Std.U64 := 1#u64 <<< 15#i32

/-- [serac::rule::TOP_WIRE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.TOP_WIRE : Result Std.U64 := 1#u64 <<< 14#i32

/-- [serac::rule::POOL]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.POOL : Result Std.U64 := 1#u64 <<< 19#i32

/-- [serac::rule::TAGS]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.TAGS : Result Std.U64 := 1#u64 <<< 18#i32

/-- [serac::rule::ONCE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible] def _root_.serac.rule.ONCE : Result Std.U64 := 1#u64 <<< 11#i32

/-- [serac::rule::KIT_ONCE]
    Source: 'serac/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.serac.rule.KIT_ONCE : Result Std.U64 := 1#u64 <<< 28#i32

end serac
