import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Runs.Pass
open Common
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset MoulinMajority Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G}

theorem field_helper {i : Party G} (hi : i ∉ t.rounders) (o : PartyState G) (d : ℕ → Pair) :
    t.plan.roundingMessage t i { o with dither := d } = t.plan.roundingMessage t i o := by
  simp only [Plan.roundingMessage, if_neg hi]

theorem audit_helper {i : Party G} (hi : i ∉ t.rounders) (o : PartyState G) (d : ℕ → Pair) (r : Broadcast G) :
    t.plan.audit t i { o with dither := d } r = t.plan.audit t i o r := by
  simp only [Plan.audit, hi, false_and, if_false]
  rfl

theorem sentAt_dith {i : Party G} (hi : i ∉ t.rounders) (γ : ℕ → Broadcast G) (n : ℕ) (o : PartyState G) (d : ℕ → Pair) :
    (sentAt t γ i n).body { o with dither := d } = (sentAt t γ i n).body o := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rw [sentAt_two]; rfl
  · rw [sentAt_three]; simp only [field_helper hi]; rfl
  · rw [sentAt_show l l']
    by_cases h4 : n = 4
    · subst h4; simp only [if_true, audit_helper hi]; rfl
    · simp only [if_neg h4]; rfl
  · rw [sentAt_eleven]; rfl
  · rw [sentAt_twelve]; rfl
  · rw [sentAt_thirteen]; rfl
  · rw [sentAt_fourteen]; rfl
  · rw [sentAt_fifteen]; rfl
  · rw [sentAt_sixteen]; rfl
  · rw [sentAt_seventeen]; rfl
  · rw [sentAt_lock l]
end MoulinMajority.Packed.CoordinatorWitness.Show
