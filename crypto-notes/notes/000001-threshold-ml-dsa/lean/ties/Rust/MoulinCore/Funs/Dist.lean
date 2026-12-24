-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Hadamard
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::dist::SIGNS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.SIGNS : Std.Usize := 14#usize

/-- [moulin_core::dist::BITS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.BITS : Std.Usize := 7#usize

/-- [moulin_core::dist::M]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.M : Array Std.I64 14#usize :=
  Array.make 14#usize [
    3619#i64, (-315)#i64, 3996#i64, (-16632)#i64, 12137#i64, (-2316)#i64,
    (-488)#i64, 2319#i64, (-309)#i64, 406#i64, (-1354)#i64, (-8323)#i64,
    (-446)#i64, (-3430)#i64
    ]

/-- [moulin_core::dist::V]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.V : Array Std.I64 14#usize :=
  Array.make 14#usize [
    102#i64, 745#i64, 99#i64, 3126#i64, (-2489)#i64, 877#i64, 569#i64, 242#i64,
    746#i64, 718#i64, 851#i64, 1997#i64, 727#i64, 1440#i64
    ]

/-- [moulin_core::dist::BLOCK]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.BLOCK : Result Std.Usize := hadamard.ORDER

/-- [moulin_core::dist::COORDINATES]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.COORDINATES : Std.Usize := 2816#usize

/-- [moulin_core::dist::ATTEMPTS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.ATTEMPTS : Result Std.Usize := do
  let i ← dist.BLOCK
  i / dist.COORDINATES

/-- [moulin_core::dist::MOST_ATTEMPTS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.MOST_ATTEMPTS : Std.Usize := 32#usize

/-- [moulin_core::dist::ALPHA]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.ALPHA : Std.U64 := 472433829120#u64

/-- [moulin_core::dist::NOISE_SCALE]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.NOISE_SCALE : Result Std.U64 := 6#u64 * dist.ALPHA

/-- [moulin_core::dist::NUMBERS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.NUMBERS : Std.Usize := 12#usize

/-- [moulin_core::dist::NUMBER_BITS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.NUMBER_BITS : Std.Usize := 46#usize

/-- [moulin_core::dist::THRESHOLDS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.THRESHOLDS : Array (Std.Usize × Std.U64 × Std.U32) 13#usize :=
  Array.make 13#usize [
    (0#usize, 35171044321101#u64, 31#u32), (1#usize, 35157716557195#u64,
    32#u32), (2#usize, 35131061056156#u64, 33#u32), (3#usize,
    35077750268263#u64, 34#u32), (4#usize, 34971130405929#u64, 35#u32),
    (5#usize, 34757904388039#u64, 36#u32), (6#usize, 34331561979729#u64,
    37#u32), (7#usize, 33479753327689#u64, 38#u32), (8#usize,
    31783118078596#u64, 39#u32), (9#usize, 28444844837152#u64, 40#u32),
    (10#usize, 22182373592940#u64, 41#u32), (11#usize, 14379542418763#u64,
    42#u32), (11#usize, 2514429550063#u64, 42#u32)
    ]

/-- [moulin_core::dist::NOISE_BITS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.NOISE_BITS : Std.Usize := 124#usize

/-- [moulin_core::dist::NOISE_PERIOD]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.NOISE_PERIOD : Std.Usize := 31#usize

/-- [moulin_core::dist::CANDIDATES]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.CANDIDATES : Std.Usize := 2#usize

/-- [moulin_core::dist::CANDIDATE_BITS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.CANDIDATE_BITS : Std.Usize := 44#usize

/-- [moulin_core::dist::CELL_LOG]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.CELL_LOG : Std.U32 := 37#u32

/-- [moulin_core::dist::CELLS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.dist.CELLS : Std.Usize := 120#usize

/-- [moulin_core::dist::TOP_BITS]
    Source: 'moulin/core/src/dist.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.dist.TOP_BITS : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize dist.CELL_LOG)
  dist.CANDIDATE_BITS - i

end moulin_core
