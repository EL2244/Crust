import RimeCapped.Witness.Any.Premises
/-! # Places of signers, the sums of the shares, and masks that cancel -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
variable {G : Sharing}

/-! ## Places -/
theorem at_injective (S : Signers G) : Injective S.at := (S.1.orderEmbOfFin S.2).injective
theorem at_mem (S : Signers G) (n : Fin G.ρ.T) : S.at n ∈ S.1 := orderEmbOfFin_mem _ _ _
theorem exists_at {S : Signers G} {i : Party G} (h : i ∈ S.1) : ∃ n, S.at n = i := by
  have : i ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [range_orderEmbOfFin]; exact h
  exact this
theorem sum_at {M : Type} [AddCommMonoid M] (S : Signers G) (f : Party G → M) : ∑ n, f (S.at n) = ∑ i ∈ S.1, f i :=
  sum_bij (fun n _ => S.at n) (fun n _ => at_mem S n) (fun _ _ _ _ e => at_injective S e)
    (fun _ h => (exists_at h).imp fun _ e => ⟨mem_univ _, e⟩) fun _ _ => rfl
theorem mem_honest {S : Signers G} {n : Fin G.ρ.T} : S.at n ∈ S.honest ↔ S.at n ∉ G.C.1 := mem_sdiff.trans (and_iff_right (at_mem S n))
theorem exists_at_honest {S : Signers G} {i : Party G} (h : i ∈ S.honest) : ∃ n, S.at n = i ∧ S.at n ∉ G.C.1 :=
  (exists_at (mem_sdiff.1 h).1).imp fun _ e => ⟨e, e ▸ (mem_sdiff.1 h).2⟩
theorem sdiff_nonempty (h : 1 ≤ G.ρ.T) (S : Signers G) (U : PieceSet G) : (S.1 \ U.1).Nonempty :=
  sdiff_nonempty_of_card_lt_card (by rw [S.2, U.2]; omega)
theorem honest_nonempty (h : 1 ≤ G.ρ.T) (S : Signers G) : S.honest.Nonempty := sdiff_nonempty h S G.C

/-! ## Shares -/
theorem real_zero : real 0 = 0 := Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
theorem nearest_zero : nearest 0 = 0 := Prod.ext (funext fun _ => by simp [nearest, whole]) (funext fun _ => by simp [nearest, whole])
/-- A sum over the pieces, where the hidden piece is replaced by 0. -/
theorem sum_shown {M : Type} [AddCommMonoid M] (key : Key G) (f : PieceSet G → Pair → M) (h0 : f G.C 0 = 0) (s : Finset (PieceSet G)) :
    ∑ U ∈ s, f U (key.piece U) = (if G.C ∈ s then f G.C (key.piece G.C) else 0) + ∑ U ∈ s, f U (key.shown.piece U) := by
  have e (U) (hU : U ≠ G.C) : key.shown.piece U = key.piece U := update_of_ne hU ..
  split_ifs with h
  · rw [← add_sum_erase _ _ h, ← add_sum_erase _ _ h, show key.shown.piece G.C = 0 from update_self .., h0, zero_add]
    exact congrArg _ (sum_congr rfl fun U hU => by rw [e U (ne_of_mem_erase hU)])
  · rw [zero_add]
    exact sum_congr rfl fun U hU => by rw [e U fun c => h (c ▸ hU)]
variable (k : Key G) (S : Signers G) {i : Party G}
theorem rest_split (i : Party G) :
    k.rest i S = (if i ∉ G.C.1 then (1 / #S.honest : ℝ) • real (k.piece G.C) else 0) + k.shown.rest i S := by
  unfold Key.rest
  rw [sum_shown k (fun U x => (1 / #(S.1 \ U.1) : ℝ) • real x) (by rw [real_zero, smul_zero]), add_sub_assoc]
  simp only [mem_filter, mem_univ, true_and]
  rfl
theorem answering_split (i : Party G) : k.answering i S =
    (if i ∈ S.honest ∧ ∀ l ∈ S.honest, i ≤ l then (nearest (k.piece G.C)).1 else 0) + k.shown.answering i S := by
  unfold Key.answering
  rw [sum_shown k (fun _ x => (nearest x).1) (by rw [nearest_zero]; rfl)]
  exact congrArg (· + _) (if_congr (mem_filter.trans (and_iff_right (mem_univ _))) rfl rfl)
theorem rest_shown (h : i ∈ G.C.1) : k.rest i S = k.shown.rest i S := by rw [rest_split, if_neg (not_not.2 h), zero_add]
theorem answering_shown (h : i ∈ G.C.1) : k.answering i S = k.shown.answering i S := by
  rw [answering_split, if_neg fun c => (mem_sdiff.1 c.1).2 h, zero_add]
/-- A nonempty set has one least member. -/
theorem sum_least {M : Type} [AddCommMonoid M] {s t : Finset (Party G)} (h : s.Nonempty) (ht : s ⊆ t) (x : M) :
    ∑ i ∈ t, (if i ∈ s ∧ ∀ l ∈ s, i ≤ l then x else 0) = x := by
  rw [sum_eq_single_of_mem (s.min' h) (ht (min'_mem s h)) fun i _ ne =>
    if_neg fun c => ne (le_antisymm (c.2 _ (min'_mem s h)) (min'_le s i c.1)), if_pos ⟨min'_mem s h, fun l hl => min'_le s l hl⟩]
theorem answering_sum (h : 1 ≤ G.ρ.T) : ∑ i ∈ S.1, k.answering i S = ∑ U, (nearest (k.piece U)).1 := by
  simp only [Key.answering, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun U _ => by convert sum_least (sdiff_nonempty h S U) sdiff_subset (nearest (k.piece U)).1
theorem rest_sum (h : 1 ≤ G.ρ.T) : ∑ i ∈ S.1, k.rest i S =
    ∑ U, real (k.piece U) - ∑ X : Group G, (#(X.1 ∩ S.1) * G.weight #X.1 #(X.1 ∩ S.1)) • real (k.estimate X) := by
  simp only [Key.rest, sum_sub_distrib, sum_filter]
  congr 1 <;> rw [sum_comm] <;> refine sum_congr rfl fun U _ => ?_
  · rw [← sum_filter, sum_const, filter_not, filter_mem_eq_inter, sdiff_inter_self_left, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 (sdiff_nonempty h S U).card_pos.ne'), one_smul]
  · rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_comm S.1, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
theorem shares : Shares := by
  intro G k S h
  have ne := honest_nonempty h S
  have one (i) (hi : i ∈ S.honest) : k.rest i S = (1 / #S.honest : ℝ) • real (k.piece G.C) + k.shown.rest i S := by
    rw [rest_split, if_pos (mem_sdiff.1 hi).2]
  refine ⟨⟨answering_sum k S h, rest_sum k S h⟩, ⟨?_, ?_⟩, fun i hi => ⟨one i hi, ?_⟩, fun i hi => ⟨rest_shown k S hi, answering_shown k S hi⟩⟩
  · rw [sum_congr rfl one, sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 ne.card_pos.ne'), one_smul]
  · rw [sum_congr rfl fun i _ => answering_split k S i, sum_add_distrib, sum_least ne Subset.rfl]
  · rw [answering_split]; exact congrArg (· + _) (if_congr (and_iff_right hi) rfl rfl)

/-! ## Masks -/
theorem masks_cancel (s : Finset (Party G)) (m : Party G → Party G → Masked) :
    ∑ i ∈ s, ∑ l, (if i < l then (if l ∈ s.erase i then m (min i l) (max i l) else 0) else
      -(if l ∈ s.erase i then m (min i l) (max i l) else 0)) = 0 := by
  have e (i l : Party G) : (if i < l then (if l ∈ s.erase i then m (min i l) (max i l) else 0) else
      -(if l ∈ s.erase i then m (min i l) (max i l) else 0)) =
      if l ∈ s then (if i < l then m i l else 0) - (if l < i then m l i else 0) else 0 := by
    rcases lt_trichotomy i l with c | rfl | c
    · simp [c, c.le, c.ne', c.not_gt]
    · simp
    · by_cases h : l ∈ s <;> simp [c, c.le, c.ne, c.not_gt, h]
  simp only [e, sum_ite_mem, univ_inter, sum_sub_distrib]
  rw [sum_comm, sub_self]
end RimeCapped.Any.Wit
