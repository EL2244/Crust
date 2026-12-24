import Glaze.SetCounts.Statement.Counts
/-! # Sets by their honest members, and the two counts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace SetCounts
open Finset Matrix
variable {n : ℕ} {W R : Type} [AddCommGroup W] [Fintype R] {F : Frame n W}

theorem card_out (h : F.Sized) : #F.Hᶜ = F.T - 1 := by
  obtain ⟨a, b, c⟩ := h
  rw [card_compl, Fintype.card_fin, a, Frame.m]; omega
theorem honest_mem (h : F.Sized) (S : F.Signers) : F.honest S ∈ Icc 1 F.m := by
  have a := card_inter_add_card_sdiff S.1 F.H
  have b : #(S.1 \ F.H) ≤ #F.Hᶜ := card_le_card fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
  have c : #(S.1 ∩ F.H) ≤ #F.H := card_le_card inter_subset_right
  rw [card_out h] at b; rw [S.2] at a; rw [h.1] at c
  have := h.2.1
  exact mem_Icc.2 ⟨by unfold Frame.honest; omega, c⟩
theorem card_sets (h : F.Sized) (t : ℕ) : #{S | F.honest S = t} = F.sets t := by
  by_cases ht : t ≤ F.T
  swap
  · rw [Frame.sets, if_neg ht, card_eq_zero, filter_eq_empty_iff]
    exact fun S _ e => ht (e ▸ (card_le_card inter_subset_left).trans_eq S.2)
  rw [Frame.sets, if_pos ht, ← card_out h, ← show #F.H = F.N - F.T + 1 from h.1, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij (fun S _ => (S.1 ∩ F.H, S.1 \ F.H)) (fun S hS => ?_) (fun S _ S' _ e => ?_) fun y hy => ?_
  · have a := card_inter_add_card_sdiff S.1 F.H
    have b : #(S.1 ∩ F.H) = t := (mem_filter.1 hS).2
    rw [S.2] at a
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, b⟩, mem_powersetCard.2 ⟨fun i hi => mem_compl.2 (mem_sdiff.1 hi).2, by simp only; omega⟩⟩
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    exact Subtype.ext (by rw [← inter_union_sdiff_eq S.1, ← inter_union_sdiff_eq S'.1]; exact congrArg₂ _ a b)
  · obtain ⟨⟨a, a'⟩, b, b'⟩ := (mem_product.1 hy).imp mem_powersetCard.1 mem_powersetCard.1
    have d : Disjoint y.1 y.2 := disjoint_left.2 fun i h1 h2 => mem_compl.1 (b h2) (a h1)
    have e1 : (y.1 ∪ y.2) ∩ F.H = y.1 := by
      ext i; simp only [mem_inter, mem_union]; exact ⟨fun ⟨c, d⟩ => c.resolve_right fun e => mem_compl.1 (b e) d, fun c => ⟨.inl c, a c⟩⟩
    have e2 : (y.1 ∪ y.2) \ F.H = y.2 := by
      ext i; simp only [mem_sdiff, mem_union]; exact ⟨fun ⟨c, d⟩ => c.resolve_left fun e => d (a e), fun c => ⟨.inr c, mem_compl.1 (b c)⟩⟩
    exact ⟨⟨y.1 ∪ y.2, by rw [card_union_of_disjoint d]; omega⟩, mem_filter.2 ⟨mem_univ _, by rw [Frame.honest, e1, a']⟩, Prod.ext e1 e2⟩
where inter_union_sdiff_eq (S : Finset (Fin F.N)) : S ∩ F.H ∪ S \ F.H = S := by rw [union_comm, sdiff_union_inter]
theorem sets : Sets := fun _ _ _ _ h => ⟨honest_mem h, card_sets h⟩
/-- A sum over all sets, by the count of honest members. -/
theorem sum_sets (h : F.Sized) (f : ℕ → ℝ) : ∑ S, f (F.honest S) = ∑ t ∈ Icc 1 F.m, F.sets t * f t := by
  rw [← sum_fiberwise_of_maps_to (g := F.honest) fun S _ => honest_mem h S]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (g := fun _ => f t) fun S hS => by rw [(mem_filter.1 hS).2], sum_const, nsmul_eq_mul, card_sets h]

variable {set : R → F.Signers} {X : R → Square n} {A A' : Square n}
theorem by_party (h : F.Sized) (hA : F.ByParty set X A) : ((F.m : ℝ) • A - ∑ r, (F.honest (set r) : ℝ) • X r).PosSemidef := by
  have := posSemidef_sum F.H hA
  rw [sum_sub_distrib, sum_const, h.1, sum_comm' (t' := univ) (s' := fun r => (set r).1 ∩ F.H) (by simp [and_comm])] at this
  simpa only [sum_const, Nat.cast_smul_eq_nsmul, Frame.honest] using this
theorem by_set (h : F.Sized) (hA : F.BySet set X A') {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ((∑ t ∈ Icc 1 F.m, F.sets t * f t) • A' - ∑ r, f (F.honest (set r)) • X r).PosSemidef := by
  have := posSemidef_sum univ fun S _ => (hA S).smul (hf (F.honest S))
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_sets h, smul_sum] at this
  rwa [sum_congr rfl fun S _ => sum_congr rfl (g := fun r => f (F.honest (set r)) • X r) fun r hr => by rw [(mem_filter.1 hr).2], sum_fiberwise] at this
theorem weight_nonneg (t : ℕ) : 0 ≤ F.weight t := by unfold Frame.weight; positivity
theorem counts : Counts := fun _ _ _ _ _ F set X h hX A A' => by
  refine ⟨fun ν hν a a' => ?_, fun a' => by_set h a' weight_nonneg, fun υ hυ a => ?_⟩
  · have := (((by_party h a).smul hν).add (by_set h a' (f := fun t => (F.weight t - ν * t)⁺) fun _ => posPart_nonneg _)).add
      (posSemidef_sum univ fun r _ => (hX r).smul (a := ν * F.honest (set r) + (F.weight (F.honest (set r)) - ν * F.honest (set r))⁺ - F.weight (F.honest (set r)))
        (by linarith [le_posPart (F.weight (F.honest (set r)) - ν * F.honest (set r))]))
    convert this using 1
    simp only [Frame.leaked, smul_sub, smul_smul, smul_sum, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
    abel
  · have := ((by_party h a).smul (sq_nonneg υ)).add (posSemidef_sum univ fun r _ => (hX r).smul (a := υ ^ 2 * F.honest (set r) - F.weight (F.honest (set r))) (by
      have m := honest_mem h (set r)
      have t : (0 : ℝ) < F.honest (set r) := by exact_mod_cast (mem_Icc.1 m).1
      have e : F.weight (F.honest (set r)) = (1 / F.honest (set r) - F.p (F.honest (set r))) ^ 2 * F.honest (set r) := by rw [Frame.weight]; field_simp
      rw [e, sub_nonneg]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hυ _ m).trans (le_abs_self _))) t.le))
    convert this using 1
    simp only [Frame.leaked, smul_sub, smul_smul, smul_sum, sub_smul, sum_sub_distrib]
    abel
end SetCounts
