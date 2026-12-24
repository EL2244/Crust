-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::rule::KIT_FACTORS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.KIT_FACTORS : Result Std.U64 := 1#u64 <<< 14#i32

/-- [outside_tables::rule::FACTORS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.FACTORS : Result Std.U64 := 1#u64 <<< 12#i32

/-- [outside_tables::rule::SCREENS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.SCREENS : Result Std.U64 := 1#u64 <<< 11#i32

/-- [outside_tables::rule::holds]:
    Source: 'outside-tables/src/rule.rs' -/
def _root_.outside_tables.rule.holds (without : Std.U64) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [outside_tables::rule::BOTH_TOKENS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.BOTH_TOKENS : Result Std.U64 := 1#u64 <<< 13#i32

/-- [outside_tables::rule::WRAPS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.WRAPS : Result Std.U64 := 1#u64 <<< 10#i32

/-- [outside_tables::rule::MAKER_PADS]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.MAKER_PADS : Result Std.U64 := 1#u64 <<< 16#i32

/-- [outside_tables::rule::TOKEN_ATTEMPT]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.TOKEN_ATTEMPT : Result Std.U64 := 1#u64 <<< 9#i32

/-- [outside_tables::rule::TOKEN_MARK]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.TOKEN_MARK : Result Std.U64 := 1#u64 <<< 8#i32

/-- [outside_tables::rule::VERDICT]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.VERDICT : Result Std.U64 := 1#u64 <<< 1#i32

/-- [outside_tables::rule::RESPOND_AFTER]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.RESPOND_AFTER : Result Std.U64 := 1#u64 <<< 3#i32

/-- [outside_tables::rule::DIGEST]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.DIGEST : Result Std.U64 := 1#u64 <<< 19#i32

/-- [outside_tables::rule::PASSED]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.PASSED : Result Std.U64 := 1#u64 <<< 18#i32

/-- [outside_tables::rule::COIN_TEST]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.rule.COIN_TEST : Std.U64 := 1#u64

/-- [outside_tables::rule::ORDER]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.rule.ORDER : Result Std.U64 := 1#u64 <<< 5#i32

/-- [outside_tables::rule::SHOWING]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.SHOWING : Result Std.U64 := 1#u64 <<< 7#i32

/-- [outside_tables::rule::CLOSING]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.CLOSING : Result Std.U64 := 1#u64 <<< 2#i32

/-- [outside_tables::rule::LIVE]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.rule.LIVE : Result Std.U64 := 1#u64 <<< 4#i32

/-- [outside_tables::rule::FINAL]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.rule.FINAL : Result Std.U64 := 1#u64 <<< 6#i32

/-- [outside_tables::rule::KIT_MARK]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.KIT_MARK : Result Std.U64 := 1#u64 <<< 15#i32

/-- [outside_tables::rule::DISTINCT]
    Source: 'outside-tables/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.rule.DISTINCT : Result Std.U64 := 1#u64 <<< 17#i32

end outside_tables
