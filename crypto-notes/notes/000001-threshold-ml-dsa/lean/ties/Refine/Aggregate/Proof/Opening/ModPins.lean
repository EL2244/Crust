import Aggregate.Outer.Statement.Compiled
import Refine.Aggregate.Proof.Opening.Pins

namespace Refine.Aggregate.Opening.Mod
open Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate.Opening
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

theorem pins_range : ∀ b : Cls, ∀ kd ∈ kindOf own b, ClassRange (pinOf own b) kd := by
  decide +kernel

end Refine.Aggregate.Opening.Mod
