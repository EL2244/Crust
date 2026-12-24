import Ml87.Glaze.Groups.Finished.Statement
/-! # The quorum, and one reader -/
namespace Glaze.Game.Finished
open Finset Classical
variable {N : ℕ} {ν : Type} {P : Pool N ν} {l : List (Act N ν)}

theorem meet {T : ℕ} {L A B : Finset (Fin N)} (hA : A ⊆ L) (hB : B ⊆ L) (a : quorum #L T ≤ #A) (b : quorum #L T ≤ #B) : T ≤ #(A ∩ B) := by
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset hA hB)
  unfold quorum at a b; omega
theorem quorum_holds : Quorum := by
  refine ⟨fun N T L pos le => ⟨fun A hA B hB => meet hA hB, ?_⟩, rfl, rfl, rfl⟩
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := L) (n := quorum #L T - 1) (by unfold quorum; omega)
  have c := card_sdiff_add_card_eq_card hA
  by_cases h : #(L \ A) ≤ #A
  · obtain ⟨B, h₁, h₂, cB⟩ := exists_subsuperset_card_eq (sdiff_subset (s := L) (t := A)) h (card_le_card hA)
    refine ⟨A, hA, B, h₂, cA, cB, ?_⟩
    have := card_union_add_card_inter A B
    have : #L ≤ #(A ∪ B) := card_le_card fun x hx => by
      by_cases e : x ∈ A
      exacts [mem_union_left _ e, mem_union_right _ (h₁ (mem_sdiff.2 ⟨hx, e⟩))]
    unfold quorum at cA; omega
  · obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := L \ A) (n := #A) (by omega)
    refine ⟨A, hA, B, hB.trans sdiff_subset, cA, cB, ?_⟩
    rwa [disjoint_iff_inter_eq_empty.1 (disjoint_sdiff.mono_right hB), card_empty]
def Act.pair : Act N ν → ν | vote _ p | take _ p => p
/-- All acts of one party name one pair. -/
theorem one_pair (h : P.Runs Eq l) : ∀ a ∈ l, ∀ b ∈ l, a.who = b.who → a.pair = b.pair := by
  induction h with
  | nil => simp
  | @cons c l _ _ ok ih =>
    have new (b) (hb : b ∈ l) (e : b.who = c.who) : b.pair = c.pair := by
      rcases c with ⟨i, p⟩ | ⟨i, p⟩
      · exact absurd e (ok.2.2 b hb)
      · have := ok.2.2
        split at this
        · obtain ⟨q, rfl, rfl⟩ := this.1 b hb e; rfl
        · exact absurd e (this.2 b hb)
    intro a ha b hb e
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    exacts [rfl, (new b hb' e.symm).symm, new a ha' e, ih a ha' b hb' e]
/-- A take shows a set of makers of the tested size, whose honest members have acted on this pair, or will if the pair is full. -/
theorem backed {same} (h : P.Runs same l) {i p} (hi : .take i p ∈ l) : P.set p ⊆ P.L ∧ (P.s ≤ #(P.set p) ∧ ¬ P.voted ∨
    ∃ V ⊆ P.L, P.s ≤ #V ∧ ∀ v ∈ V, v ∉ P.U → ∃ a ∈ l, a.who = v ∧ a.pair = p) := by
  induction h with
  | nil => cases hi
  | @cons c l _ _ ok ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨ok.2.1, ?_⟩
      have := ok.2.2
      split at this
      · obtain ⟨V, a, b, c⟩ := this.2
        refine .inr ⟨V, a, b, fun v hv n => ?_⟩
        rcases c v hv with e | rfl | e
        exacts [absurd e n, ⟨_, .head _, rfl, rfl⟩, ⟨_, .tail _ e, rfl, rfl⟩]
      · exact .inl ⟨this.1, ‹_›⟩
    · exact (ih hi).imp_right (.imp_right fun ⟨V, a, b, c⟩ => ⟨V, a, b, fun v hv n => let ⟨x, hx, e⟩ := c v hv n; ⟨x, .tail _ hx, e⟩⟩)
theorem oneReader : OneReader := by
  intro N ν P l p q few s run hp hq
  have crowd {p} (h : P.Full l p) : ∃ V ⊆ P.L, P.s ≤ #V ∧ ∀ v ∈ V, v ∉ P.U → ∃ a ∈ l, a.who = v ∧ a.pair = p := by
    obtain ⟨i, hi, n⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le h.1)
    obtain ⟨sub, ⟨big, -⟩ | c⟩ := backed run (h.2 i (mem_sdiff.2 ⟨hi, n⟩))
    exacts [⟨_, sub, big, fun v hv n => ⟨_, h.2 v (mem_sdiff.2 ⟨hv, n⟩), rfl, rfl⟩⟩, c]
  obtain ⟨V, a, b, c⟩ := crowd hp
  obtain ⟨V', a', b', c'⟩ := crowd hq
  obtain ⟨v, hv, n⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le (meet a a' (s ▸ b) (s ▸ b')))
  obtain ⟨x, hx, e, rfl⟩ := c v (mem_inter.1 hv).1 n
  obtain ⟨y, hy, e', rfl⟩ := c' v (mem_inter.1 hv).2 n
  exact one_pair run x hx y hy (e.trans e'.symm)

end Glaze.Game.Finished
