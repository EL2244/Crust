import MoulinHelped.Proof.Selection.SmallJudge
open MoulinMajority
noncomputable section
namespace MoulinHelped.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem narrow_key2 (hG : G.Ok) {L : Finset (Party G)} (hL : #L ≤ G.f ρ) (ht : 2 * G.f ρ + 1 ≤ G.minBatch ρ) (p1 : Selector G)
    {S : List (Party G)} (hS : S.Nodup) (hSon : ∀ i ∈ S, i ∈ G.members ρ) (hSlen : S.length = G.minBatch ρ)
    {named : List (Party G)} (hnL : ∀ i ∈ named, i ∈ L) (hnd : named.Nodup) (hSn : ∀ i ∈ S, i ∉ named)
    (hfew : G.f ρ ≤ 2 * named.length) (hM : p1.matched.Pairwise Disjoint)
    (hM2 : ∀ e ∈ p1.matched, #e = 2 ∧ ¬ Disjoint e L ∧ Disjoint e named.toFinset)
    {x : Party G → Vals} (hfit : (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome) (n : ℕ) :
    (blameByDecoding ρ p1 S x (n + 1) named).2 = none ∨ named.length < (blameByDecoding ρ p1 S x (n + 1) named).1.length := by
  obtain ⟨c0, hc0⟩ := fit_isSome.1 hfit
  have hs : S.filter (· ∉ named) = S := List.filter_eq_self.2 fun i hi => by simpa using hSn i hi
  have hX : p1.matched.filter (Disjoint · named.toFinset) = p1.matched :=
    List.filter_eq_self.2 fun e he => by simpa using (hM2 e he).2.2
  simp only [blameByDecoding, hs, hX]
  cases hmv : misfitValue ρ x S with
  | none => left; rfl
  | some v =>
    right
    obtain ⟨k, rfl, hk⟩ : ∃ k, v = (x · k) ∧ fit G.point S.toFinset (G.f ρ) (x · k) = none := by
      unfold misfitValue at hmv; split_ifs at hmv with h
      exact ⟨Nat.find h, (Option.some.inj hmv).symm, Nat.find_spec h⟩
    set M := p1.matched
    set Y := S.filter fun i => ∀ e ∈ M, i ∉ e with hYdef
    have hYnd : Y.Nodup := hS.filter _
    have hmemY : ∀ i, i ∈ Y ↔ i ∈ S ∧ ∀ e ∈ M, i ∉ e := fun i => by simp [hYdef]
    have hA : ∀ j ∈ Y, j ∉ L → x j k = curve (G.f ρ) (fun m => c0 m k) (G.point j) := fun j hj hjL => by
      rw [hc0 j (by simp [((hmemY j).1 hj).1, hjL]), curve_index]
    set E := M.foldr (· ∪ ·) ∅
    set Yf := Y.toFinset
    set Sf := S.toFinset
    have hE1 : #(E \ L) ≤ M.length := honest_in_pairs M hM fun e he => ⟨(hM2 e he).1, (hM2 e he).2.1⟩
    have hE2 : M.length ≤ #(L ∩ E) := liars_in_pairs M hM fun e he => (hM2 e he).2.1
    have hYS : Yf ⊆ Sf := fun i hi => List.mem_toFinset.2 ((hmemY i).1 (List.mem_toFinset.1 hi)).1
    have hHY : (Sf \ L) \ Yf ⊆ E \ L := by
      intro i hi
      obtain ⟨hiH, hiY⟩ := mem_sdiff.1 hi
      obtain ⟨hiS, hiL⟩ := mem_sdiff.1 hiH
      have : ¬ ∀ e ∈ M, i ∉ e := fun h => hiY (List.mem_toFinset.2 ((hmemY i).2 ⟨List.mem_toFinset.1 hiS, h⟩))
      push Not at this
      obtain ⟨e, he, hie⟩ := this
      exact mem_sdiff.2 ⟨mem_ends.2 ⟨e, he, hie⟩, hiL⟩
    have hc1 := card_le_card hHY
    have hc5 := card_inter_add_card_sdiff (Sf \ L) Yf
    have hc7 := card_sdiff_add_card_inter Sf L
    have hSf : #Sf = S.length := List.toFinset_card_of_nodup hS
    have hnf : #named.toFinset = named.length := List.toFinset_card_of_nodup hnd
    have hdisS : Disjoint (Sf ∩ L) named.toFinset := by
      rw [disjoint_left]; intro i hi hin
      exact hSn i (List.mem_toFinset.1 (mem_inter.1 hi).1) (List.mem_toFinset.1 hin)
    have hcS := card_le_card (union_subset inter_subset_right fun i hi => hnL i (List.mem_toFinset.1 hi) :
      Sf ∩ L ∪ named.toFinset ⊆ L)
    rw [card_union_of_disjoint hdisS] at hcS
    have hdis1 : Disjoint (L ∩ Yf) named.toFinset := by
      rw [disjoint_left]; intro i hi hin
      exact hSn i ((hmemY i).1 (List.mem_toFinset.1 (mem_inter.1 hi).2)).1 (List.mem_toFinset.1 hin)
    have hdis2 : Disjoint (L ∩ Yf ∪ named.toFinset) (L ∩ E) := by
      rw [disjoint_left]; intro i hi hiE
      obtain ⟨e, he, hie⟩ := mem_ends.1 (mem_inter.1 hiE).2
      rcases mem_union.1 hi with h | h
      · exact ((hmemY i).1 (List.mem_toFinset.1 (mem_inter.1 h).2)).2 e he hie
      · exact disjoint_left.1 (hM2 e he).2.2 hie h
    have hc6 := card_le_card (union_subset (union_subset inter_subset_left
      fun i hi => hnL i (List.mem_toFinset.1 hi)) inter_subset_left : L ∩ Yf ∪ named.toFinset ∪ L ∩ E ⊆ L)
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1] at hc6
    have hsplit : #Yf = #((Sf \ L) ∩ Yf) + #(L ∩ Yf) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext i; constructor
        · intro hi; by_cases hiL : i ∈ L
          · exact mem_union_right _ (mem_inter.2 ⟨hiL, hi⟩)
          · exact mem_union_left _ (mem_inter.2 ⟨mem_sdiff.2 ⟨hYS hi, hiL⟩, hi⟩)
        · intro hi; rcases mem_union.1 hi with h | h <;> exact (mem_inter.1 h).2
      · rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.1 (mem_inter.1 h1).1).2 (mem_inter.1 h2).1
    have hYlen : Y.length = #Yf := (List.toFinset_card_of_nodup hYnd).symm
    have hYf : #(L ∩ Y.toFinset) = #(L ∩ Yf) := rfl
    obtain ⟨c, hc, hcA⟩ := decode_honest hG hYnd (fun i hi => hSon i ((hmemY i).1 hi).1) hA (by rw [hYf]; omega)
    have hoffA : (off ρ (x · k) c Y).toFinset ⊆ L ∩ Yf := by
      intro i hi
      simp only [off, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
      refine mem_inter.2 ⟨?_, List.mem_toFinset.2 hi.1⟩
      by_contra hiL
      exact hi.2 (by rw [curve_coeffs hcA, ← hA i hi.1 hiL])
    have hoffl : (off ρ (x · k) c Y).length ≤ #(L ∩ Yf) := by
      have hnd' : (off ρ (x · k) c Y).Nodup := hYnd.filter _
      rw [← List.toFinset_card_of_nodup hnd']; exact card_le_card hoffA
    simp only [Option.elim, hc]
    split_ifs with hlt
    · exfalso; omega
    · obtain ⟨l', hl'⟩ := judge_append ρ p1 S x n (named ++ off ρ (x · k) c S)
      rw [hl', List.append_assoc, List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (List.append_ne_nil_of_left_ne_nil (off_ne_nil hk c) _))
end MoulinHelped.Bound
