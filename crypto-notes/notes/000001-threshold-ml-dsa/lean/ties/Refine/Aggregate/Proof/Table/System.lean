import Refine.Aggregate.Proof.Layers.Carry
import Refine.Aggregate.Proof.Layers.Last
import Refine.Aggregate.Proof.Opening.Batch
import Refine.Aggregate.Proof.Opening.Level
import Refine.Aggregate.Proof.Table.Loop
import Refine.Aggregate.Proof.Table.Own
open aggregate_verify.outer.steps

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)

variable [X : aggregate_verify.Ext]

def CoreDecides (A : Prop) (sys : systems.system.System 4#usize) (kind : ℕ) (c : Claimed) (proof : Slice U64) : Prop :=
  ∀ k ∈ sys.params.val[kind]?, ∀ o ∈ sys.own, check_outer k sys.stack c proof o.val ⦃ r => r = .Ok () ↔ A ⦄

end Refine.Aggregate.Table
