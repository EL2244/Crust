-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
import Rust.LargeEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : Ext]

/-- [large_engine::rule::off]:
    Source: 'large-engine/src/rule.rs' -/
def _root_.large_engine.rule.off (without : Std.U64) (rule1 : Std.U64) : Result Bool := do
  ok false

/-- [large_engine::rule::LIST_ENDS]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.LIST_ENDS : Result Std.U64 := 1#u64 <<< 61#i32

/-- [large_engine::rule::LIST_OWN]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.LIST_OWN : Result Std.U64 := 1#u64 <<< 62#i32

/-- [large_engine::rule::LIST_MACS]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.LIST_MACS : Result Std.U64 := 1#u64 <<< 63#i32

/-- [large_engine::rule::JOIN]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible] def _root_.large_engine.rule.JOIN : Result Std.U64 := 1#u64 <<< 40#i32

/-- [large_engine::rule::FIRST]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.FIRST : Result Std.U64 := 1#u64 <<< 41#i32

/-- [large_engine::rule::SECOND]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.SECOND : Result Std.U64 := 1#u64 <<< 42#i32

/-- [large_engine::rule::NOTES]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.NOTES : Result Std.U64 := 1#u64 <<< 43#i32

/-- [large_engine::rule::FORM]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible] def _root_.large_engine.rule.FORM : Result Std.U64 := 1#u64 <<< 44#i32

/-- [large_engine::rule::LAST_SUM]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.LAST_SUM : Result Std.U64 := 1#u64 <<< 45#i32

/-- [large_engine::rule::MIX]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible] def _root_.large_engine.rule.MIX : Result Std.U64 := 1#u64 <<< 46#i32

/-- [large_engine::rule::ECHO_ENDS]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.ECHO_ENDS : Result Std.U64 := 1#u64 <<< 47#i32

/-- [large_engine::rule::GROUP_ECHO]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.GROUP_ECHO : Result Std.U64 := 1#u64 <<< 48#i32

/-- [large_engine::rule::KEPT_ROWS]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.KEPT_ROWS : Result Std.U64 := 1#u64 <<< 32#i32

/-- [large_engine::rule::ROOT_ROW]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.ROOT_ROW : Result Std.U64 := 1#u64 <<< 33#i32

/-- [large_engine::rule::IOTA_ROW]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.IOTA_ROW : Result Std.U64 := 1#u64 <<< 34#i32

/-- [large_engine::rule::DOMAIN]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.DOMAIN : Result Std.U64 := 1#u64 <<< 35#i32

/-- [large_engine::rule::RAISED]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.RAISED : Result Std.U64 := 1#u64 <<< 36#i32

/-- [large_engine::rule::BLIND]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.rule.BLIND : Result Std.U64 := 1#u64 <<< 37#i32

/-- [large_engine::rule::Y0]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible] def _root_.large_engine.rule.Y0 : Result Std.U64 := 1#u64 <<< 38#i32

/-- [large_engine::rule::X0]
    Source: 'large-engine/src/rule.rs' -/
@[global_simps, irreducible] def _root_.large_engine.rule.X0 : Result Std.U64 := 1#u64 <<< 39#i32

end large_engine
