import Refine.MoulinMajorityFull.Witness.Spec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Sends)

theorem three_on (ρ : ℕ) : three.members ρ = if ρ = 0 then univ else ∅ := by
  by_cases h : ρ = 0
  · subst h; ext j; simp [Setup.members, three]
  · rw [if_neg h]; exact eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm

theorem three_ok : three.Ok := by
  refine ⟨fun j => ⟨by simp [three], by simp only [three]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    have : a.val < b.val := hab
    show a.val + 1 < b.val + 1
    omega
  · rw [three_on]
    split_ifs
    · simp [Setup.f, three]; decide
    · simp
  · rw [three_on]
    split_ifs
    · exact .inr ⟨by simp [three], by rw [card_univ, Fintype.card_fin]; exact le_rfl, by simp [three, Up.most]⟩
    · exact .inl rfl

theorem kit_ok : kit.Ok := by
  refine ⟨three_ok, fun j => ?_, fun _ => rfl, fun _ _ => List.length_replicate ..⟩
  show j.val + 1 ≤ #(three.members 0)
  rw [three_on, if_pos rfl, card_univ, Fintype.card_fin]
  exact j.isLt

end Refine.MoulinMajorityFull.Witness
