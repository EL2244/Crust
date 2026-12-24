-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.LargeEngine.Funs
import Rust.LargeEngineKeys.Funs
import Rust.LargeEngineSupply.Funs
import Rust.LargeEngineRing.Funs
import Rust.LargeEngineCheck.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::relay::Relay]
    Source: 'large-engine/src/relay.rs' -/
structure relay.Relay where
  plan : program.Plan
  view : Array Std.U8 64#usize
  round : Std.Usize
  held : alloc.vec.Vec (alloc.vec.Vec base.Data)
  fits : supply.Fits
  readers : alloc.vec.Vec base.Matrix
  stopped : Bool
  without : Std.U64

/-- [large_engine::relay::Sent]
    Source: 'large-engine/src/relay.rs' -/
structure relay.Sent (B : Type) (Clause0_Word : Type) where
  bits : base.Planes base.Bit Std.U64
  squares : base.Planes B Clause0_Word
  e : base.Planes base.Bit Std.U64
  theta : base.Planes B Clause0_Word
  sizes : alloc.vec.Vec Std.Usize

/-- [large_engine::run::Run]
    Source: 'large-engine/src/run.rs' -/
structure run.Run where
  plan : program.Plan
  me : Std.Usize
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  points : alloc.vec.Vec base.Data
  drafts : alloc.vec.Vec (alloc.vec.Vec base.Data)
  turns : supply.Turns
  view : Array Std.U8 64#usize
  round : Std.Usize
  note : Array Std.U8 32#usize
  prover : Option check.Prover
  listed : alloc.vec.Vec base.Data
  last : alloc.vec.Vec base.Data
  stopped : Bool
  without : Std.U64

end large_engine
