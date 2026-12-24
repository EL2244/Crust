import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FewStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Main
/-! # Moves from few honest old parties -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold
namespace Few
theorem width_ok (G : Setup) (hG : G.Ok) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (h : (Task.reshare S key ρ : Task G).Ok) :
    1 ≤ (Task.reshare S key ρ : Task G).width ∧ (Task.reshare S key ρ : Task G).width ≤ #(S \ G.corrupt) ∧ (Task.reshare S key ρ : Task G).degree true = G.f ρ := by
  obtain ⟨hs, hne, he, -⟩ := h
  simp only [Task.parties, Task.committee, Task.Enough] at hs hne he
  have h2 := hG.2 key.committee
  have hm : G.members key.committee ≠ ∅ := by
    obtain ⟨x, hx⟩ := hne; exact Finset.ne_empty_of_mem (hs hx)
  have hf : G.f key.committee < G.threshold key.committee := by
    rcases h2.2.2 with h | h
    · exact absurd h hm
    · exact h.1.2
  have hc : #(S ∩ G.corrupt) ≤ G.f key.committee := (card_le_card (inter_subset_inter_right hs)).trans h2.2.1
  have := card_sdiff_add_card_inter S G.corrupt
  refine ⟨?_, ?_, rfl⟩ <;> simp only [Task.width, Task.dealers, Task.f, Task.committee, Finset.length_sort] <;> omega
theorem seeded_honest (G : Setup) (hG : G.Ok) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (h : (Task.reshare S key ρ : Task G).Ok) (i : Party G) (hi : i ∈ S) :
    ∃ j ∈ (Task.reshare S key ρ : Task G).seeded true i, j ∈ G.members ρ ∧ j ∉ G.corrupt := by
  obtain ⟨hs, -, -, hρ, -, hne⟩ := h
  simp only [Task.parties, Task.committee] at hs hρ hne
  have h2 := hG.2 ρ
  have hm : G.members ρ ≠ ∅ := hne.ne_empty
  have hN : 2 * G.f ρ + 1 ≤ #(G.members ρ) := by
    rcases h2.2.2 with h | h
    · exact absurd h hm
    · exact (le_max_right _ _).trans h.2.1
  have hi' : i ∉ G.members ρ := by
    have := hs hi; simp only [Setup.members, mem_filter, mem_univ, true_and] at this ⊢; omega
  have hd : (Task.reshare S key ρ : Task G).dealtTo true = (G.members ρ).sort (· ≤ ·) := by simp [Task.dealtTo, Task.receivers, hm]
  set l := (Task.reshare S key ρ : Task G).seeded true i with hl
  have e : l = (((G.members ρ).sort (· ≤ ·)).rotate ((Task.reshare S key ρ : Task G).dealers.idxOf i + 1)).take (G.f ρ + 1) := by
    rw [hl, Task.seeded, hd, if_neg (by simpa using hi')]; rfl
  have nd : l.Nodup := by rw [e]; exact (List.nodup_rotate.2 (Finset.sort_nodup _ _)).sublist (List.take_sublist _ _)
  have len : l.length = G.f ρ + 1 := by rw [e]; simp; omega
  have sub : ∀ j ∈ l, j ∈ G.members ρ := by
    intro j hj; rw [e] at hj; have := List.mem_of_mem_take hj; simpa using this
  by_contra hno
  push Not at hno
  have : l.toFinset ⊆ G.members ρ ∩ G.corrupt := by
    intro j hj; have hj := List.mem_toFinset.1 hj; exact mem_inter.2 ⟨sub j hj, hno j hj (sub j hj)⟩
  have := (card_le_card this).trans h2.2.1
  rw [List.toFinset_card_of_nodup nd] at this; omega
theorem from_T (G : Setup) (hG : G.Ok) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (hs : S ⊆ G.members key.committee) (hT : #S = G.threshold key.committee) (hne : S.Nonempty)
    (hρ : ρ ≠ key.committee) (hn : (G.members ρ).Nonempty) (hf : G.f key.committee + 1 = G.threshold key.committee) (hc : #(S ∩ G.corrupt) = G.f key.committee) :
    (Task.reshare S key ρ : Task G).Ok ∧ (Task.reshare S key ρ : Task G).width = 1 ∧ #(S \ G.corrupt) = 1 := by
  have a := hG.2 ρ; have b := hG.2 key.committee
  have pa : G.params ρ = .c32 := by
    rcases a.2.2 with h | h
    · exact absurd h hn.ne_empty
    · exact h.2.2
  have pb : G.params key.committee = .c32 := by
    rcases b.2.2 with h | h
    · exact absurd h (hne.mono hs).ne_empty
    · exact h.2.2
  have := card_sdiff_add_card_inter S G.corrupt
  refine ⟨⟨hs, hne, hT.ge, hρ, pa.trans pb.symm, hn⟩, ?_, by omega⟩
  simp only [Task.width, Task.dealers, Task.f, Task.committee, Finset.length_sort]; omega
theorem fromFew : FromFew := by
  obtain ⟨G, T, K, h3, -, -, -, -, -, -, -, fits, x, y, a, -, -, -, -, mv⟩ := MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.met
  obtain ⟨n0, c0, t0, f0⟩ := h3 0 (by decide); obtain ⟨n1, -⟩ := h3 1 (by decide)
  have : (G.members 0 \ G.corrupt).Nonempty := card_pos.1 (by have := card_sdiff_add_card_inter (G.members 0) G.corrupt; omega)
  obtain ⟨h, hh⟩ := this
  have hn : h ∉ G.members 0 ∩ G.corrupt := fun u => (mem_sdiff.1 hh).2 (mem_inter.1 u).2
  have sub : insert h (G.members 0 ∩ G.corrupt) ⊆ G.members 0 := insert_subset (mem_sdiff.1 hh).1 inter_subset_left
  have cS : #(insert h (G.members 0 ∩ G.corrupt)) = 64 := by rw [card_insert_of_notMem hn, c0]
  have cC : #(insert h (G.members 0 ∩ G.corrupt) ∩ G.corrupt) = 63 := by
    rw [insert_inter_of_notMem (mem_sdiff.1 hh).2, inter_assoc, inter_self, c0]
  have one : #(insert h (G.members 0 ∩ G.corrupt) \ G.corrupt) = 1 := by have := card_sdiff_add_card_inter (insert h (G.members 0 ∩ G.corrupt)) G.corrupt; omega
  refine ⟨G, K, x, y, _, fits, sub, n0, cS, one, fun key e => ?_⟩
  have ok := from_T G fits.1.1 (insert h (G.members 0 ∩ G.corrupt)) key 1 (by rw [e]; exact sub) (by rw [e, cS, t0]) (insert_nonempty _ _) (by omega) (card_pos.1 (by omega)) (by rw [e, f0, t0]) (by rw [e, cC, f0])
  refine ⟨ok.1, ok.2.1, fun i => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := (mv key e).2 i
  refine ⟨a₁, a₂, a₃, fun j hj => a₄ j ?_⟩
  simp only [mates, everyone, Task.parties, Task.receivers] at hj ⊢
  by_cases u : i ∈ G.members 1
  · simp only [u, if_true] at hj ⊢
    exact mem_erase.2 ⟨(mem_erase.1 hj).1, (mem_union.1 (mem_erase.1 hj).2).elim (fun v => mem_union_left _ (sub v)) (mem_union_right _)⟩
  · simp only [u, if_false] at hj ⊢
    exact hj
end Few
theorem deals : Deals := fun G S key ρ hG h => ⟨Few.width_ok G hG S key ρ h, Few.seeded_honest G hG S key ρ h⟩
theorem from_few : FromFew := Few.fromFew
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
