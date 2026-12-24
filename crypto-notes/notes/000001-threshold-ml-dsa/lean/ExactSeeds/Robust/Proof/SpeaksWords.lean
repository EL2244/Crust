import RobustTools.Proof.WordsLaw
/-! The message of the host of words at one position, from true values, the terms of corrupt senders and earlier messages. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open SeedEngine (Points Slots)
open RobustTools (Wording room extend)
variable {H : Type} [Fintype H] {f : ℕ} {G : Wording H f} (L : G.Log) (b : G.Send) (u : G.Msg) (e : G.Pos) {P E : Finset H}
  (t m : H → G.R e)

theorem act_unused (h : (b.frame e).P = ∅) : L.message b u e = 0 := by
  simp only [Wording.Log.message, h, notMem_empty, if_false]
variable (hj : b.j ∈ P) (hc : b.j ∉ G.corrupt) (hE : L.earlier b e = E) (sub : ∀ l ∈ E, l ∈ P ∧ l ∉ G.corrupt) (own : b.t e = t b.j)
  (gap : ∀ l ∈ E, L.gap b e l = m l - t l)
include hj hE sub own gap
/-- A packed position. -/
theorem act_packed {σ : Finset G.S} (h : b.frame e = ⟨P, .inl σ⟩) (zero : ∀ l ∈ G.corrupt, L.gap b e l = 0) {B : Finset H}
    (hB : ∀ l, l ∈ B ↔ (l ∈ G.corrupt ∧ l ∈ P) ∨ l ∈ E) {τ : G.S → G.R e} {y : H → G.R e}
    (hτ : room P σ G.corrupt ≤ #E → ∀ s ∈ σ, τ s = (G.slots e).decode P t s) (hy : ∀ l ∈ G.corrupt, y l = t l) (hy' : ∀ l ∈ E, y l = m l) :
    L.message b u e = if #E < room P σ G.corrupt then u e else extend (G.slots e) σ τ B y b.j := by
  simp only [Wording.Log.message, h, hj, if_true, hE, RobustTools.Shape.σ, Sum.elim_inl, id]
  split_ifs with k
  · rfl
  have k := not_lt.1 k
  obtain rfl : B = G.corrupt ∩ P ∪ E := by ext l; simp [hB]
  have w := (RobustTools.Proof.wordLater H _ _ _ (G.slots e) G.corrupt P E σ t m b.j (fun l k => mem_sdiff.2 (sub l k)) hj).1 k
  rw [own, RobustTools.Proof.Word.extend_congr (y' := fun l => if l ∈ G.corrupt then 0 else m l - t l), w]
  · refine RobustTools.Proof.Word.lagrange_congr _ _ ?_ _
    rintro (s | l) hl
    · exact (hτ k s (inl_mem_disjSum.1 hl)).symm
    · simp only [Sum.elim_inr]
      split_ifs with c
      · exact (hy l c).symm
      · exact (hy' l ((mem_union.1 (inr_mem_disjSum.1 hl)).resolve_left fun q => c (mem_inter.1 q).1)).symm
  · intro l hl
    split_ifs with c
    · exact zero l c
    · exact gap l ((mem_union.1 hl).resolve_left fun q => c (mem_inter.1 q).1)
include hc in
/-- A position that is not packed. -/
theorem act_summed {s : G.S} (h : b.frame e = ⟨P, .inr s⟩) (few : #G.corrupt ≤ f) (big : 2 * f + 1 ≤ #P) (new : b.j ∉ E) {last : Prop}
    (hl : last ↔ ∀ l ∈ P, l ∉ G.corrupt → l ≠ b.j → l ∈ E) {B : Finset H} (hB : ∀ l, l ∈ B ↔ l ∈ G.corrupt ∧ l ∈ P) {τ : G.R e}
    {y : H → G.R e} (hτ : last → τ = ∑ l ∈ P, t l) (hy : ∀ l ∈ G.corrupt, y l = t l) :
    L.message b u e = if last then τ - ∑ l ∈ B, y l - ∑ l ∈ E, m l else u e := by
  simp only [Wording.Log.message, h, hj, if_true, hE, RobustTools.Shape.σ, Sum.elim_inr]
  have cnt := (RobustTools.Proof.wordCount H G.S f G.corrupt P {s} few (by simpa using big)).2 (card_singleton s)
  have inside : E ⊆ (P \ G.corrupt).erase b.j := fun l k => mem_erase.2 ⟨fun q => new (q ▸ k), mem_sdiff.2 (sub l k)⟩
  have one := card_erase_add_one (mem_sdiff.2 ⟨hj, hc⟩)
  have all : last ↔ E = (P \ G.corrupt).erase b.j := hl.trans
    ⟨fun k => inside.antisymm fun l q => k l (mem_sdiff.1 (mem_of_mem_erase q)).1 (mem_sdiff.1 (mem_of_mem_erase q)).2 (ne_of_mem_erase q),
      fun k l a c n => k ▸ mem_erase.2 ⟨n, mem_sdiff.2 ⟨a, c⟩⟩⟩
  by_cases k : last
  · have q := all.1 k
    obtain rfl : B = G.corrupt ∩ P := by ext l; simp [hB]
    rw [if_pos k, if_neg (by rw [q]; omega), own, sum_congr rfl gap, hτ k, ← sub_eq_add_neg,
      (RobustTools.Proof.wordLater H _ _ _ (G.slots e) G.corrupt P E {s} t m b.j (fun l k => mem_sdiff.2 (sub l k)) hj).2 q hc,
      sum_congr rfl fun l a => hy l (mem_inter.1 a).1]
  · have lt := card_lt_card (ssubset_of_ne_of_subset (fun q => k (all.2 q)) inside)
    rw [if_neg k, if_pos (by omega)]
end ExactSeeds.Robust.Proof
