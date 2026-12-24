import MoulinUnaided.Proof.EngineWitness.CtlEasy
import MoulinUnaided.Proof.EngineWitness.CtlLong
import MoulinUnaided.Proof.EngineWitness.CtlRound
import MoulinUnaided.Proof.EngineWitness.Own
import MoulinUnaided.Proof.EngineWitness.SmallNull
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

theorem given : Given := ⟨ownR, nulls, rangedOf⟩
theorem needed_all : (∀ n ∈ [Test.e1, .e2, .binds, .claims, .e6, .e7], Needed n (1 / 2)) ∧ Needed .ko (1 / 2 ^ 33) := by
  refine ⟨?_, needed_ko given⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [needed_t14 given, needed_t16 given, needed_binds given, needed_claims given, needed_t19 given, needed_t20 given]
end MoulinUnaided.Engine.Witness.Ctl
