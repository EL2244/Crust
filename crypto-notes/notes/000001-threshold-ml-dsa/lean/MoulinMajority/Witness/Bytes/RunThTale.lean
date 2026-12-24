import MoulinMajority.Witness.Bytes.RunThHub
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

theorem th_acc_found (key : KeyInfo) (M : List (Finset (Party T3))) :
    ∃ x ∈ (thAcc key M).1.2.2.1, x.2.silent ≠ [] ∧ x.2.Sound (thAcc key M).1.1.committee T3.corrupt (T3.corrupt ∪ (thAcc key M).1.2.2.2) x.1 := by
  refine ⟨([caS0, caS1, caS2], thFound key), List.mem_singleton_self _, ?_, ?_⟩
  · have := th_some [caS0, caS1, caS2] (by simp)
    rcases this with h | h | h | h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact h
    · simp at h
  · exact th_true _ _ _ _ fun i _ => Finset.mem_union_right _ (Finset.mem_univ i)

theorem th_acc_not_misled (key : KeyInfo) (hk : key.committee = 0) (M : List (Finset (Party T3))) (level : ℕ) :
    ¬ BlameFails level (thAcc key M).1 := by
  obtain ⟨hn, hp⟩ := th_note key.committee ({ matched := M, allowed := [caS0, caS1, caS2] } : Selector T3) [caS0, caS1, caS2] (thFound key) rfl rfl rfl rfl rfl
  refine th_not_misled key _ [caS0, caS1, caS2] (thFound key) univ hn hp
    (th_true _ _ _ _ fun i _ => Finset.mem_union_right _ (Finset.mem_univ i)) (th_some _ (by simp)) ?_ level
  rw [hk, ca_on]
  decide
end MoulinMajority.OnBytes.Witness
