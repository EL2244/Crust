-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::rule::holds]:
    Source: 'frazil-large/src/rule.rs' -/
def _root_.frazil_large.rule.holds (without : Std.U64) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [frazil_large::rule::COVER]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.COVER : Result Std.U64 := 1#u64 <<< 7#i32

/-- [frazil_large::rule::PAIRS]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.PAIRS : Result Std.U64 := 1#u64 <<< 22#i32

/-- [frazil_large::rule::MU]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.MU : Result Std.U64 := 1#u64 <<< 21#i32

/-- [frazil_large::rule::USE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.USE : Result Std.U64 := 1#u64 <<< 17#i32

/-- [frazil_large::rule::POSITION]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.POSITION : Result Std.U64 := 1#u64 <<< 16#i32

/-- [frazil_large::rule::OWNER]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.OWNER : Result Std.U64 := 1#u64 <<< 12#i32

/-- [frazil_large::rule::DIGEST]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.DIGEST : Result Std.U64 := 1#u64 <<< 11#i32

/-- [frazil_large::rule::EACH_BLIND]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.EACH_BLIND : Result Std.U64 := 1#u64 <<< 2#i32

/-- [frazil_large::rule::CHALLENGE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.CHALLENGE : Result Std.U64 := 1#u64 <<< 20#i32

/-- [frazil_large::rule::WRAPPED_MACS]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.WRAPPED_MACS : Result Std.U64 := 1#u64 <<< 3#i32

/-- [frazil_large::rule::COIN_BLIND]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.COIN_BLIND : Result Std.U64 := 1#u64 <<< 1#i32

/-- [frazil_large::rule::WRAP]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.WRAP : Std.U64 := 1#u64

/-- [frazil_large::rule::GIVEN_MACS]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.GIVEN_MACS : Result Std.U64 := 1#u64 <<< 23#i32

/-- [frazil_large::rule::EACH_TRACE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.EACH_TRACE : Result Std.U64 := 1#u64 <<< 18#i32

/-- [frazil_large::rule::MACS]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.MACS : Result Std.U64 := 1#u64 <<< 4#i32

/-- [frazil_large::rule::TRUE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.TRUE : Result Std.U64 := 1#u64 <<< 6#i32

/-- [frazil_large::rule::TOLD]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.TOLD : Result Std.U64 := 1#u64 <<< 19#i32

/-- [frazil_large::rule::NEXT_KEY]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.NEXT_KEY : Result Std.U64 := 1#u64 <<< 13#i32

/-- [frazil_large::rule::OWN_POINT]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.OWN_POINT : Result Std.U64 := 1#u64 <<< 5#i32

/-- [frazil_large::rule::SHOWING]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.SHOWING : Result Std.U64 := 1#u64 <<< 15#i32

/-- [frazil_large::rule::ATTEMPT_ONCE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.ATTEMPT_ONCE : Result Std.U64 := 1#u64 <<< 8#i32

/-- [frazil_large::rule::COIN_ONCE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.COIN_ONCE : Result Std.U64 := 1#u64 <<< 9#i32

/-- [frazil_large::rule::KIT_ONCE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.KIT_ONCE : Result Std.U64 := 1#u64 <<< 10#i32

/-- [frazil_large::rule::LATER]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.LATER : Result Std.U64 := 1#u64 <<< 14#i32

/-- [frazil_large::rule::FORGET]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.FORGET : Result Std.U64 := 1#u64 <<< 24#i32

/-- [frazil_large::rule::OWN_KEY]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.OWN_KEY : Result Std.U64 := 1#u64 <<< 25#i32

/-- [frazil_large::rule::LOAD_SLOTS]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.rule.LOAD_SLOTS : Result Std.U64 := 1#u64 <<< 26#i32

/-- [frazil_large::rule::TIE]
    Source: 'frazil-large/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.rule.TIE : Result Std.U64 := 1#u64 <<< 40#i32

end frazil_large
