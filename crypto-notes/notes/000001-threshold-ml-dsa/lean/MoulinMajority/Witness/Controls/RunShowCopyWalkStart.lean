import MoulinMajority.Witness.Controls.GameSame
import MoulinMajority.Witness.Controls.RunShowCopyHalfDefs
import MoulinMajority.Witness.Controls.RunShowWalkStart
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

def cIdx (j : Party G3) : ℕ := j.val

theorem cIdx_inj : Set.InjOn cIdx (t3.parties : Set (Party G3)) := fun _ _ _ _ h => Fin.ext h

theorem kOf_own (j : Party G3) : ∀ k, (Task.plan t3).party t3 j = .send {} k → kOf own j = k := by
  intro k hk
  simp only [kOf, own_eq, hk]

theorem half_start (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3) :
    HalfC t3 T δ r cIdx 0 ∅ (w3 own) := by
  have hrun (j : Party G3) : runAtC t3 T δ r 0 j = fresh t3 j (kOf own j) := by
    obtain ⟨k, hk⟩ := member_first t3 j
    simp only [runAtC, hk, kOf_own j k hk]
  refine ⟨fun j _ => ?_, fun c' b hb => ?_, fun b hb => ?_, fun h => ?_, fun _ => rfl, ?_⟩
  · simp only [notMem_empty, if_false, hrun]
    rcases seat3_cases j with rfl | rfl | rfl <;> rfl
  · have hlt : c' < 3 := by have := (List.getElem?_eq_some_iff.1 hb).1; simpa [w3] using this
    exact ⟨⟨c', hlt⟩, by simp [t3_old], rfl⟩
  · simp only [w3, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  · simp at h
  · intro i _ m hm s k hs hie
    simp only [notMem_empty, if_false, Nat.le_zero] at hm
    subst hm
    obtain ⟨k', hk'⟩ := member_first t3 i
    simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie
    simp at hie
end MoulinMajority.Ablation.Game
