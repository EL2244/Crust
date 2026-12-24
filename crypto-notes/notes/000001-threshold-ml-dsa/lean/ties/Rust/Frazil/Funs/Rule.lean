-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::rule::FAIR_ROUNDING]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.FAIR_ROUNDING : Result Std.U64 := 1#u64 <<< 18#i32

/-- [frazil::rule::holds]:
    Source: 'frazil/src/rule.rs' -/
def _root_.frazil.rule.holds (without : Std.U64) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [frazil::rule::OTHER_COVERS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.OTHER_COVERS : Result Std.U64 := 1#u64 <<< 14#i32

/-- [frazil::rule::COVERS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.COVERS : Result Std.U64 := 1#u64 <<< 13#i32

/-- [frazil::rule::ROW_NUMBER]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.ROW_NUMBER : Result Std.U64 := 1#u64 <<< 15#i32

/-- [frazil::rule::ALL_SETS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.ALL_SETS : Result Std.U64 := 1#u64 <<< 1#i32

/-- [frazil::rule::SIGNED_FORM]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.SIGNED_FORM : Result Std.U64 := 1#u64 <<< 20#i32

/-- [frazil::rule::ZEROS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.ZEROS : Result Std.U64 := 1#u64 <<< 58#i32

/-- [frazil::rule::REST_CHAIN]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.REST_CHAIN : Result Std.U64 := 1#u64 <<< 57#i32

/-- [frazil::rule::TAGS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.TAGS : Result Std.U64 := 1#u64 <<< 42#i32

/-- [frazil::rule::GAMMA]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.GAMMA : Result Std.U64 := 1#u64 <<< 16#i32

/-- [frazil::rule::FORM]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.FORM : Result Std.U64 := 1#u64 <<< 56#i32

/-- [frazil::rule::HIDDEN_COIN]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.HIDDEN_COIN : Result Std.U64 := 1#u64 <<< 11#i32

/-- [frazil::rule::COIN_KEY]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.COIN_KEY : Std.U64 := 1#u64

/-- [frazil::rule::POSITION]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.POSITION : Result Std.U64 := 1#u64 <<< 10#i32

/-- [frazil::rule::DIGEST]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.DIGEST : Result Std.U64 := 1#u64 <<< 9#i32

/-- [frazil::rule::APPROVED_MESSAGE]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.APPROVED_MESSAGE : Result Std.U64 := 1#u64 <<< 27#i32

/-- [frazil::rule::APPROVED_LIST]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.APPROVED_LIST : Result Std.U64 := 1#u64 <<< 26#i32

/-- [frazil::rule::APPROVAL]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.APPROVAL : Result Std.U64 := 1#u64 <<< 25#i32

/-- [frazil::rule::REJECT_KEY]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.REJECT_KEY : Result Std.U64 := 1#u64 <<< 6#i32

/-- [frazil::rule::KEEPER_KEY]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.KEEPER_KEY : Result Std.U64 := 1#u64 <<< 7#i32

/-- [frazil::rule::SIZES]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.SIZES : Result Std.U64 := 1#u64 <<< 2#i32

/-- [frazil::rule::DISTINCT]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.DISTINCT : Result Std.U64 := 1#u64 <<< 3#i32

/-- [frazil::rule::SHOWING]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.SHOWING : Result Std.U64 := 1#u64 <<< 4#i32

/-- [frazil::rule::FORGET]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.FORGET : Result Std.U64 := 1#u64 <<< 5#i32

/-- [frazil::rule::KIT_MARK]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.KIT_MARK : Result Std.U64 := 1#u64 <<< 8#i32

/-- [frazil::rule::COMMIT_ONCE]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.COMMIT_ONCE : Result Std.U64 := 1#u64 <<< 12#i32

/-- [frazil::rule::FREE]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.FREE : Result Std.U64 := 1#u64 <<< 17#i32

/-- [frazil::rule::SIGN]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil.rule.SIGN : Result Std.U64 := 1#u64 <<< 19#i32

/-- [frazil::rule::SENDERS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.SENDERS : Result Std.U64 := 1#u64 <<< 21#i32

/-- [frazil::rule::SECOND_MU]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.SECOND_MU : Result Std.U64 := 1#u64 <<< 22#i32

/-- [frazil::rule::MOVE_BODY]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.MOVE_BODY : Result Std.U64 := 1#u64 <<< 23#i32

/-- [frazil::rule::MOVE_BOUND]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.MOVE_BOUND : Result Std.U64 := 1#u64 <<< 24#i32

/-- [frazil::rule::GUARDS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.GUARDS : Result Std.U64 := 1#u64 <<< 40#i32

/-- [frazil::rule::SEEDS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.SEEDS : Result Std.U64 := 1#u64 <<< 41#i32

/-- [frazil::rule::NAMED]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.NAMED : Result Std.U64 := 1#u64 <<< 43#i32

/-- [frazil::rule::GROUPS]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.GROUPS : Result Std.U64 := 1#u64 <<< 48#i32

/-- [frazil::rule::PIECES]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.PIECES : Result Std.U64 := 1#u64 <<< 49#i32

/-- [frazil::rule::ADMITTED]
    Source: 'frazil/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil.rule.ADMITTED : Result Std.U64 := 1#u64 <<< 44#i32

end frazil
