import Block.Engine.Proof.Witness.CtlEasy
import Block.Engine.Proof.Witness.CtlLong
import Block.Engine.Proof.Witness.CtlRound
import Block.Engine.Proof.Witness.Own
import Block.Engine.Proof.Witness.SmallNull
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.Test.e1)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

theorem given : Given := ⟨ownR, nulls, rangedOf⟩
theorem needed_all : (∀ n ∈ [Test.e1, .e2, .binds, .claims, .e6, .e7], Needed n (1 / 2)) ∧ Needed .ko (1 / 2 ^ 33) := by
  refine ⟨?_, needed_ko given⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [needed_t14 given, needed_t16 given, needed_binds given, needed_claims given, needed_t19 given, needed_t20 given]
end MoulinBlock.Engine.Witness.Ctl
