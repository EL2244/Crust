import MoulinHelped.Proof.Selection.SmallJudge
open MoulinMajority
noncomputable section
namespace MoulinHelped.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem narrow_key (hG : G.Ok) {L : Finset (Party G)} (hL : #L ≤ G.f ρ) (ht : 2 * G.f ρ + 1 ≤ G.minBatch ρ) (p1 : Selector G)
    {S : List (Party G)} (hS : S.Nodup) (hSon : ∀ i ∈ S, i ∈ G.members ρ) (hSlen : S.length = G.minBatch ρ)
    {named : List (Party G)} (hnL : ∀ i ∈ named, i ∈ L) (hnd : named.Nodup) (hSn : ∀ i ∈ S, i ∉ named)
    (hfew : G.f ρ ≤ 2 * named.length) (hM : p1.matched.Pairwise Disjoint)
    (hM2 : ∀ e ∈ p1.matched, ¬ Disjoint e L ∧ Disjoint e named.toFinset ∧ ∀ i ∈ e, i ∉ S)
    {x : Party G → Vals} (hfit : (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome) (n : ℕ) :
    (blameByDecoding ρ p1 S x (n + 1) named).2 = none ∨ named.length < (blameByDecoding ρ p1 S x (n + 1) named).1.length := by
  obtain ⟨c0, hc0⟩ := fit_isSome.1 hfit
  have hs : S.filter (· ∉ named) = S := List.filter_eq_self.2 fun i hi => by simpa using hSn i hi
  have hX : p1.matched.filter (Disjoint · named.toFinset) = p1.matched :=
    List.filter_eq_self.2 fun e he => by simpa using (hM2 e he).2.1
  have hY : S.filter (fun i => ∀ e ∈ p1.matched, i ∉ e) = S :=
    List.filter_eq_self.2 fun i hi => by simp only [decide_eq_true_eq]; exact fun e he hie => (hM2 e he).2.2 i hie hi
  simp only [blameByDecoding, hs, hX, hY]
  cases hmv : misfitValue ρ x S with
  | none => left; rfl
  | some v =>
    right
    obtain ⟨k, rfl, hk⟩ : ∃ k, v = (x · k) ∧ fit G.point S.toFinset (G.f ρ) (x · k) = none := by
      unfold misfitValue at hmv; split_ifs at hmv with h
      exact ⟨Nat.find h, (Option.some.inj hmv).symm, Nat.find_spec h⟩
    have hA : ∀ j ∈ S, j ∉ L → x j k = curve (G.f ρ) (fun m => c0 m k) (G.point j) := fun j hj hjL => by
      rw [hc0 j (by simp [hj, hjL]), curve_index]
    set E := p1.matched.foldr (· ∪ ·) ∅
    have hE2 : p1.matched.length ≤ #(L ∩ E) := liars_in_pairs p1.matched hM fun e he => (hM2 e he).1
    have hnf : #named.toFinset = named.length := List.toFinset_card_of_nodup hnd
    have hdis1 : Disjoint (L ∩ S.toFinset) named.toFinset := by
      rw [disjoint_left]; intro i hi hin
      exact hSn i (List.mem_toFinset.1 (mem_inter.1 hi).2) (List.mem_toFinset.1 hin)
    have hdis2 : Disjoint (L ∩ S.toFinset ∪ named.toFinset) (L ∩ E) := by
      rw [disjoint_left]; intro i hi hiE
      obtain ⟨e, he, hie⟩ := mem_ends.1 (mem_inter.1 hiE).2
      rcases mem_union.1 hi with h | h
      · exact (hM2 e he).2.2 i hie (List.mem_toFinset.1 (mem_inter.1 h).2)
      · exact disjoint_left.1 (hM2 e he).2.1 hie h
    have hsub : L ∩ S.toFinset ∪ named.toFinset ∪ L ∩ E ⊆ L := union_subset (union_subset inter_subset_left
      fun i hi => hnL i (List.mem_toFinset.1 hi)) inter_subset_left
    have hc6 := card_le_card hsub
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1] at hc6
    have hSf : #S.toFinset = S.length := List.toFinset_card_of_nodup hS
    obtain ⟨c, hc, hcA⟩ := decode_honest hG hS hSon hA (by omega)
    have hoffA : (off ρ (x · k) c S).toFinset ⊆ L ∩ S.toFinset := by
      intro i hi
      simp only [off, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
      refine mem_inter.2 ⟨?_, List.mem_toFinset.2 hi.1⟩
      by_contra hiL
      exact hi.2 (by rw [curve_coeffs hcA, ← hA i hi.1 hiL])
    have hoffl : (off ρ (x · k) c S).length ≤ #(L ∩ S.toFinset) := by
      have hnd' : (off ρ (x · k) c S).Nodup := hS.filter _
      rw [← List.toFinset_card_of_nodup hnd']; exact card_le_card hoffA
    simp only [Option.elim, hc]
    split_ifs with hlt
    · exfalso; omega
    · obtain ⟨l', hl'⟩ := judge_append ρ p1 S x n (named ++ off ρ (x · k) c S)
      rw [hl', List.append_assoc, List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (List.append_ne_nil_of_left_ne_nil (off_ne_nil hk c) _))
end MoulinHelped.Bound
