import MoulinMajority.Model.Bytes.Combined
open Common MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function MoulinMajority
variable {G : Setup}

theorem th_taken (l : Link G) (fits : Party G → Bytes → Prop) (S : List (Party G)) :
    ByteBlame.sortMessages l (fun _ => none) fits S = { silent := l.task.partyList } := by
  simp [ByteBlame.sortMessages]

theorem th_note (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) (hn : p.blamed = []) (hp : p.disputes = [])
    (yn : y.blamed = []) (yp : y.disputes = []) (ym : y.misfit = none) : (p.note ρ S y).blamed = [] ∧ (p.note ρ S y).disputes = [] := by
  simp [Selector.note, hn, hp, yn, yp, ym]

theorem th_not_misled (key : KeyInfo) (p : Selector G) (S : List (Party G)) (y : Finding G) (missed : Finset (Party G))
    (hn : p.blamed = []) (hp : p.disputes = []) (ht : y.Sound key.committee G.corrupt (G.corrupt ∪ missed) S) (hs : y.Nonempty)
    (hK : #(G.members key.committee) - G.threshold key.committee < #((G.corrupt ∪ missed) ∩ G.members key.committee)) (level : ℕ) :
    ¬ BlameFails level (key, p, [(S, y)], missed) := by
  simp only [BlameFails, hn, hp, List.not_mem_nil, false_and, exists_false, List.mem_singleton, exists_eq_left, false_or]
  rintro (⟨-, h | h⟩ | ⟨-, h⟩)
  · exact h ht
  · omega
  · exact h hs
theorem th_true (ρ : ℕ) (L K : Finset (Party G)) (S : List (Party G)) (hK : ∀ i ∈ S, i ∈ K) :
    Finding.Sound ρ L K S ({ silent := S.toFinset.sort (· ≤ ·) } : Finding G) := by
  refine ⟨by simp, by simp, ⟨by show (S.toFinset.sort (· ≤ ·)).Nodup; exact Finset.sort_nodup _ _, fun i hi => ?_⟩, by simp⟩
  have : i ∈ S := by simpa using hi
  exact ⟨this, hK i this⟩
theorem th_some (S : List (Party G)) (hS : S ≠ []) : ({ silent := S.toFinset.sort (· ≤ ·) } : Finding G).Nonempty := by
  refine .inr (.inr (.inl ?_))
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil S hS
  intro e
  have : i ∈ S.toFinset.sort (· ≤ ·) := by simpa using hi
  change S.toFinset.sort (· ≤ ·) = [] at e
  rw [e] at this
  exact List.not_mem_nil this
end MoulinMajority.OnBytes.Witness
