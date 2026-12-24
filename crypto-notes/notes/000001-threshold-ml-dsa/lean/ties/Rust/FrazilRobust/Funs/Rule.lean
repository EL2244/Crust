-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::rule::AUDIT_VIEW]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.AUDIT_VIEW : Result Std.U64 := 1#u64 <<< 1#i32

/-- [frazil_robust::rule::holds]:
    Source: 'frazil-robust/src/rule.rs' -/
def _root_.frazil_robust.rule.holds (without : Std.U64) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [frazil_robust::rule::AUDITED]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.rule.AUDITED : Std.U64 := 1#u64

/-- [frazil_robust::rule::NEW_BATCH]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.NEW_BATCH : Result Std.U64 := 1#u64 <<< 5#i32

/-- [frazil_robust::rule::TERM_KEYS]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.TERM_KEYS : Result Std.U64 := 1#u64 <<< 3#i32

/-- [frazil_robust::rule::ROOT]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.rule.ROOT : Result Std.U64 := 1#u64 <<< 2#i32

/-- [frazil_robust::rule::COIN_KEY]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.COIN_KEY : Result Std.U64 := 1#u64 <<< 26#i32

/-- [frazil_robust::rule::KEEPER_KEY]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.KEEPER_KEY : Result Std.U64 := 1#u64 <<< 27#i32

/-- [frazil_robust::rule::ONE_ANSWER]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.ONE_ANSWER : Result Std.U64 := 1#u64 <<< 17#i32

/-- [frazil_robust::rule::HEIGHT]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.HEIGHT : Result Std.U64 := 1#u64 <<< 16#i32

/-- [frazil_robust::rule::FROM_SEEDS]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.FROM_SEEDS : Result Std.U64 := 1#u64 <<< 29#i32

/-- [frazil_robust::rule::SKETCH_VIEW]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.SKETCH_VIEW : Result Std.U64 := 1#u64 <<< 21#i32

/-- [frazil_robust::rule::KIT_MARK]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.KIT_MARK : Result Std.U64 := 1#u64 <<< 23#i32

/-- [frazil_robust::rule::FREE]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.rule.FREE : Result Std.U64 := 1#u64 <<< 22#i32

/-- [frazil_robust::rule::DISTINCT]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.DISTINCT : Result Std.U64 := 1#u64 <<< 25#i32

/-- [frazil_robust::rule::AMONG]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.AMONG : Result Std.U64 := 1#u64 <<< 24#i32

/-- [frazil_robust::rule::HELD]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.rule.HELD : Result Std.U64 := 1#u64 <<< 20#i32

/-- [frazil_robust::rule::SHOWING]
    Source: 'frazil-robust/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rule.SHOWING : Result Std.U64 := 1#u64 <<< 18#i32

end frazil_robust
