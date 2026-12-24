-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::rule::KEPT_ROWS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.rule.KEPT_ROWS : Std.U64 := 1#u64

/-- [seed_engine::rule::OPEN_ROWS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.OPEN_ROWS : Result Std.U64 := 1#u64 <<< 1#i32

/-- [seed_engine::rule::CLAIMS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.CLAIMS : Result Std.U64 := 1#u64 <<< 2#i32

/-- [seed_engine::rule::LINK_SUMS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.LINK_SUMS : Result Std.U64 := 1#u64 <<< 3#i32

/-- [seed_engine::rule::TREE_PRODUCTS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.TREE_PRODUCTS : Result Std.U64 := 1#u64 <<< 4#i32

/-- [seed_engine::rule::TREE_LAST]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.TREE_LAST : Result Std.U64 := 1#u64 <<< 5#i32

/-- [seed_engine::rule::TREE_COINS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.TREE_COINS : Result Std.U64 := 1#u64 <<< 6#i32

/-- [seed_engine::rule::TIE_WEIGHTS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.TIE_WEIGHTS : Result Std.U64 := 1#u64 <<< 7#i32

/-- [seed_engine::rule::COIN_ROWS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.COIN_ROWS : Result Std.U64 := 1#u64 <<< 8#i32

/-- [seed_engine::rule::WEIGHTS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.WEIGHTS : Result Std.U64 := 1#u64 <<< 9#i32

/-- [seed_engine::rule::LEVEL_COINS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.LEVEL_COINS : Result Std.U64 := 1#u64 <<< 10#i32

/-- [seed_engine::rule::BLINDS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.BLINDS : Result Std.U64 := 1#u64 <<< 11#i32

/-- [seed_engine::rule::BLIND_TARGET]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.BLIND_TARGET : Result Std.U64 := 1#u64 <<< 12#i32

/-- [seed_engine::rule::BLIND_WIRE]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.BLIND_WIRE : Result Std.U64 := 1#u64 <<< 13#i32

/-- [seed_engine::rule::VERDICT_TARGET]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.VERDICT_TARGET : Result Std.U64 := 1#u64 <<< 14#i32

/-- [seed_engine::rule::VERDICT_VIEW]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.VERDICT_VIEW : Result Std.U64 := 1#u64 <<< 15#i32

/-- [seed_engine::rule::OUTSIDER_PADS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.OUTSIDER_PADS : Result Std.U64 := 1#u64 <<< 16#i32

/-- [seed_engine::rule::LAST_MASK]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.LAST_MASK : Result Std.U64 := 1#u64 <<< 17#i32

/-- [seed_engine::rule::ROUND_VIEW]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.ROUND_VIEW : Result Std.U64 := 1#u64 <<< 18#i32

/-- [seed_engine::rule::JOIN_ENDS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.JOIN_ENDS : Result Std.U64 := 1#u64 <<< 20#i32

/-- [seed_engine::rule::LOOSE_MASKS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.LOOSE_MASKS : Result Std.U64 := 1#u64 <<< 22#i32

/-- [seed_engine::rule::ROW_WEIGHTS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.ROW_WEIGHTS : Result Std.U64 := 1#u64 <<< 23#i32

/-- [seed_engine::rule::COVERS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.COVERS : Result Std.U64 := 1#u64 <<< 24#i32

/-- [seed_engine::rule::SHORT_SUMS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.SHORT_SUMS : Result Std.U64 := 1#u64 <<< 32#i32

/-- [seed_engine::rule::PART_HASHES]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.PART_HASHES : Result Std.U64 := 1#u64 <<< 25#i32

/-- [seed_engine::rule::SLOT_BLINDS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.SLOT_BLINDS : Result Std.U64 := 1#u64 <<< 26#i32

/-- [seed_engine::rule::TIE_SLOTS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.TIE_SLOTS : Result Std.U64 := 1#u64 <<< 33#i32

/-- [seed_engine::rule::CHECKS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.CHECKS : Result Std.U64 := 1#u64 <<< 36#i32

/-- [seed_engine::rule::OPEN_FROM_ALL]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.OPEN_FROM_ALL : Result Std.U64 := 1#u64 <<< 37#i32

/-- [seed_engine::rule::EARLY_ROWS]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.EARLY_ROWS : Result Std.U64 := 1#u64 <<< 39#i32

/-- [seed_engine::rule::NAMES]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.NAMES : Result Std.U64 := 1#u64 <<< 40#i32

end seed_engine
