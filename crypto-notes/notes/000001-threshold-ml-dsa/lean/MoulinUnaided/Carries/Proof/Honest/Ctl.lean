import MoulinUnaided.Carries.Proof.Honest.CtlEasy
import MoulinUnaided.Carries.Proof.Honest.CtlHalf
import MoulinUnaided.Carries.Proof.Honest.CtlLong
import MoulinUnaided.Carries.Proof.Honest.CtlRound
import MoulinUnaided.Carries.Proof.Honest.Own
import MoulinUnaided.Proof.EngineWitness.Ctl
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

theorem givenC : GivenC := ⟨ownRC, nulls, rangedOf⟩
theorem needed_allC : (∀ n ∈ [Test.e1, .e2, .binds, .claims, .e6, .e7], NeededC n (1 / 2)) ∧ NeededC .ko (1 / 2 ^ 33) := by
  refine ⟨?_, needed_koC givenC⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [needed_t14C givenC, needed_t16C givenC, needed_bindsC givenC, needed_claimsC givenC, needed_t19C givenC, needed_t20C givenC]
end MoulinUnaided.Engine.Witness.Ctl
