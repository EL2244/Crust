-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::rule::OPEN_OUTPUTS]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.OPEN_OUTPUTS : Std.U32 := 1#u32

/-- [pingo::engine::rule::WEIGHTS]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.WEIGHTS : Std.U32 := 2#u32

/-- [pingo::engine::rule::COINS]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.COINS : Std.U32 := 4#u32

/-- [pingo::engine::rule::BLIND]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.BLIND : Std.U32 := 8#u32

/-- [pingo::engine::rule::BLIND_TARGET]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.BLIND_TARGET : Std.U32 := 16#u32

/-- [pingo::engine::rule::PAD_TARGET]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.PAD_TARGET : Std.U32 := 32#u32

/-- [pingo::engine::rule::PADS]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.PADS : Std.U32 := 64#u32

/-- [pingo::engine::rule::LAST_MASK]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.LAST_MASK : Std.U32 := 128#u32

/-- [pingo::engine::rule::HASHED_COIN]
    Source: 'glaze/shared/src/engine/rule.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.rule.HASHED_COIN : Std.U32 := 512#u32

end pingo
