import MoulinMajority.Witness.Bytes.Spec
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

theorem refused : Refused := by
  intro G k α β g h s c hc
  refine ⟨fun a b => ?_, ?_, fun d => ?_⟩ <;> simp [meet, Holds, hc]

theorem passed : Passed := by
  intro G k α β x g h s hx
  rcases x with w | z
  · simp [meet]
  · cases z <;> simp_all [meet, Holds]

theorem marks : Marks := by
  intro G k s hs y c j hj hh
  have hl : c < s.parties.length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [Log.after, List.mem_append, List.mem_filter, List.mem_range]
  exact Or.inr ⟨hl, by simp [hj, hh]⟩

theorem cuts : Cuts := by
  intro G k α β f x g s c j hc hj hx
  refine ⟨fun y => { s.after k (.inr x) y with
      cut := s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j
      odd := s.odd || decide (Rare x y) }, fun y => ⟨?_, subset_union_left⟩, ?_⟩
  · simp only [mem_union, mem_filter, mem_univ, true_and]; exact Or.inr ⟨c, hc, hx, hj⟩
  · simp only [upTo]

theorem hands : Hands := by
  intro G k α β a g q f s
  simp only [meet]

theorem unended : Unended := by
  intro G k α β a h s
  refine ⟨fun hn => ?_, fun y => ?_⟩
  · cases h with
    | ret y => exact absurd rfl (hn y)
    | _ => simp [meet]
  · simp [meet]

theorem beside : Beside := ⟨refused, passed, marks, cuts, hands, unended⟩
end MoulinMajority.OnBytes.Witness
