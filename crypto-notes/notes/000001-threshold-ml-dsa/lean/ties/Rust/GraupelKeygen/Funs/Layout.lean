-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::layout::LONG_MASKS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.LONG_MASKS : Std.Usize := 256974#usize

/-- [graupel_keygen::layout::BY_SIGNS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.BY_SIGNS : Std.Usize := 2#usize

/-- [graupel_keygen::layout::SQUARES]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.SQUARES : Std.Usize := 1#usize

/-- [graupel_keygen::layout::SOURCES]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.SOURCES : Std.Usize := 0#usize

/-- [graupel_keygen::layout::TRITS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.TRITS : Std.Usize := 1#usize

/-- [graupel_keygen::layout::PRODUCTS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.PRODUCTS : Std.Usize := 0#usize

/-- [graupel_keygen::layout::SQUARE_MASKS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.layout.SQUARE_MASKS : Std.Usize := 183945#usize

/-- [graupel_keygen::layout::TRIT_TWINS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.TRIT_TWINS : Std.Usize := 5632#usize

/-- [graupel_keygen::layout::SMALL]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.SMALL : Std.Usize := 1#usize

/-- [graupel_keygen::layout::LONG]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.LONG : Std.Usize := 0#usize

/-- [graupel_keygen::layout::SIGN_SOURCES]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.layout.SIGN_SOURCES : Std.Usize := 163464#usize

/-- [graupel_keygen::layout::BY_SIGN_TWINS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.layout.BY_SIGN_TWINS : Std.Usize := 184320#usize

/-- [graupel_keygen::layout::PRODUCT_TWINS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.layout.PRODUCT_TWINS : Std.Usize := 153728#usize

/-- [graupel_keygen::layout::SMALL_ROWS]
    Source: 'graupel/keygen/src/layout.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.layout.SMALL_ROWS : Std.Usize := 16#usize

/-- [graupel_keygen::layout::placement]:
    Source: 'graupel/keygen/src/layout.rs' -/
def _root_.graupel_keygen.layout.placement : Result placement.Placement := do
  let y ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         { rows := 1#usize, masks := layout.LONG_MASKS },
         { rows := layout.SMALL_ROWS, masks := 3#usize }
         ] : Array placement.Set 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 3#usize [
         { count := layout.PRODUCT_TWINS, square := placement.Square.Unasked },
         { count := layout.TRIT_TWINS, square := placement.Square.Held },
         { count := layout.BY_SIGN_TWINS, square := placement.Square.Opened }
         ] : Array placement.Region 3#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let y2 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         { count := layout.SIGN_SOURCES, square := placement.Square.Opened },
         { count := layout.SQUARE_MASKS, square := placement.Square.Held }
         ] : Array placement.Region 2#usize))
  let ret2 := alloc.slice.Slice.into_vec y2
  placement.Placement.new
    {
      masks := 3#usize,
      sets := ret,
      twins := ret1,
      free := ret2,
      tosses := 3#usize
    }

end graupel_keygen
