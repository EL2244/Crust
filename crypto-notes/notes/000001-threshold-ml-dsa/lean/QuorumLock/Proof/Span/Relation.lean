import QuorumLock.Proof.Span.BoundOne
import QuorumLock.Proof.Span.Reduce
/-! # The relation with groups of any size -/
open Finset
open scoped BigOperators

namespace QuorumLock

theorem beta_rel_big {F : Type} [Field F] {α : Type} [DecidableEq α] (v : α → F) (Z : Finset α)
    (hv : Set.InjOn v Z) (D : ℕ) (c : α → F) (hc : ∀ a ∈ Z, c a ≠ 0) (hne : Z.Nonempty)
    (h : ∀ i : Fin D, ∑ a ∈ Z, c a * v a ^ (i : ℕ) = 0) : D + 1 ≤ Z.card := by
  by_contra hlt
  obtain ⟨a, ha⟩ := hne
  exact hc a ha (Interp.vandermonde_indep hv (by omega) c (fun i hi => h ⟨i, hi⟩) a ha)

theorem mult_zero' {F : Type} [Field F] {K : ℕ} (h : Fin K → F) : mult h 0 = 1 := by simp [mult]

theorem small_of_relation {F : Type} [Field F] {ι G : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G]
    (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (K D : ℕ) (H : G → Fin K → F)
    (hsz : Fintype.card ι ≤ 2 * D) (hr : Relation K D x H) : SmallRelation K D x H := by
  classical
  obtain ⟨S, grp, lam, hnS, hlam, hmeet, htgt, hsum⟩ := hr
  have hinj := point_injOn x hx h0 (Set.univ : Set (Option ι))
  let Pts : G → Finset (Option ι) := fun g => S.filter (fun a => grp a = g)
  choose R hRP hRc μ hμ hμt using fun g => cut_group (point x) (Pts g) (hinj.mono (Set.subset_univ _)) lam D
  let μ' : Option ι → F := fun a => if a ∈ R (grp a) then μ (grp a) a else 0
  have hrel : ∀ (k : Fin (K + 1)) (i : Fin D), ∑ a ∈ S, lam a * (mult (H (grp a)) k * point x a ^ (i : ℕ)) = 0 := by
    intro k i
    have := congrFun (congrFun hsum k) i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_apply, Pi.zero_apply] using this
  have hmaps : ∀ a ∈ S, grp a ∈ S.image grp := fun a ha => Finset.mem_image_of_mem _ ha
  have hgrp : ∀ g (i : Fin D), ∑ a ∈ Pts g, μ' a * point x a ^ (i : ℕ) = ∑ a ∈ Pts g, lam a * point x a ^ (i : ℕ) := by
    intro g i
    rw [← hμ g i, ← Finset.sum_subset (hRP g)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hg : grp a = g := (Finset.mem_filter.1 (hRP g ha)).2
      simp only [μ', hg, if_pos ha]
    · intro a ha hna
      have hg : grp a = g := (Finset.mem_filter.1 ha).2
      simp [μ', hg, hna]
  have hnew : ∀ (k : Fin (K + 1)) (i : Fin D), ∑ a ∈ S, μ' a * (mult (H (grp a)) k * point x a ^ (i : ℕ)) = 0 := by
    intro k i
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hrel k i, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : ∀ c : Option ι → F, ∑ a ∈ S with grp a = g, c a * (mult (H (grp a)) k * point x a ^ (i : ℕ)) =
        mult (H g) k * ∑ a ∈ Pts g, c a * point x a ^ (i : ℕ) := by
      intro c; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]; ring
    rw [e, e, hgrp g i]
  let S' := S.filter (fun a => μ' a ≠ 0)
  have htg : R (grp none) = Pts (grp none) ∧ ∀ a ∈ R (grp none), μ (grp none) a = lam a := hμt _ htgt
  have hnone : μ' none = lam none := by
    have hm : none ∈ Pts (grp none) := Finset.mem_filter.2 ⟨hnS, rfl⟩
    have : none ∈ R (grp none) := by rw [htg.1]; exact hm
    simp only [μ', if_pos this]; exact htg.2 none this
  refine ⟨S', grp, μ', Finset.mem_filter.2 ⟨hnS, by rw [hnone]; exact hlam _ hnS⟩,
    fun a ha => (Finset.mem_filter.1 ha).2, fun g => ?_, fun g => ?_, ?_⟩
  ·
    by_contra hno
    push Not at hno
    have hz : ∀ i : Fin D, ∑ a ∈ Pts g, lam a * point x a ^ (i : ℕ) = 0 := by
      intro i
      rw [← hgrp g i]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hS := (Finset.mem_filter.1 ha).1
      by_cases h : μ' a = 0
      · simp [h]
      · exact absurd (Finset.mem_filter.1 ha).2 (hno a (Finset.mem_filter.2 ⟨hS, h⟩))
    obtain ⟨a0, ha0, hga0⟩ := hmeet g
    have big1 : D + 1 ≤ (Pts g).card :=
      beta_rel_big (point x) (Pts g) (hinj.mono (Set.subset_univ _)) D lam
        (fun a ha => hlam a (Finset.mem_filter.1 ha).1) ⟨a0, Finset.mem_filter.2 ⟨ha0, hga0⟩⟩ hz
    have hgn : grp none ≠ g := by
      intro e
      have := htgt; rw [e] at this
      have : (Pts g).card ≤ D := this
      omega
    have hrest : ∀ i : Fin D, ∑ a ∈ S.filter (fun a => ¬ grp a = g), lam a * point x a ^ (i : ℕ) = 0 := by
      intro i
      have h0' := hrel 0 i
      simp only [mult_zero', one_mul] at h0'
      rw [← Finset.sum_filter_add_sum_filter_not S (fun a => grp a = g)] at h0'
      have := hz i
      simp only [Pts] at this
      rw [this, zero_add] at h0'
      exact h0'
    have big2 : D + 1 ≤ (S.filter (fun a => ¬ grp a = g)).card :=
      beta_rel_big (point x) _ (hinj.mono (Set.subset_univ _)) D lam
        (fun a ha => hlam a (Finset.mem_filter.1 ha).1) ⟨none, Finset.mem_filter.2 ⟨hnS, hgn⟩⟩ hrest
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun a => grp a = g)
    have hS : S.card ≤ Fintype.card ι + 1 := by
      have := Finset.card_le_univ S; simpa [Fintype.card_option] using this
    have big1' : D + 1 ≤ (S.filter fun a => grp a = g).card := big1
    omega
  ·
    refine le_trans (Finset.card_le_card fun a ha => ?_) (hRc g)
    obtain ⟨haS', hga⟩ := Finset.mem_filter.1 ha
    have hμa := (Finset.mem_filter.1 haS').2
    have : a ∈ R (grp a) := by by_contra h; exact hμa (by simp [μ', h])
    rwa [hga] at this
  · funext k i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_apply, Pi.zero_apply]
    rw [← hnew k i]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    have : μ' a = 0 := by
      by_contra h; exact ha (Finset.mem_filter.2 ⟨by assumption, h⟩)
    simp [this]

theorem relation_of_small {F : Type} [Field F] {ι G : Type} [DecidableEq G] (K D : ℕ) (x : ι → F) (H : G → Fin K → F)
    (h : SmallRelation K D x H) : Relation K D x H := by
  obtain ⟨S, grp, lam, hn, hl, hm, hs, hsum⟩ := h
  exact ⟨S, grp, lam, hn, hl, hm, hs (grp none), hsum⟩

theorem tableProb_mono {F G : Type} [Fintype F] [Fintype G] (K : ℕ) {E E' : (G → Fin K → F) → Prop}
    (h : ∀ H, E H → E' H) : tableProb K E ≤ tableProb K E' := by
  classical
  unfold tableProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun H hH => Finset.mem_filter.2 ⟨Finset.mem_univ _, h H (Finset.mem_filter.1 hH).2⟩

theorem relation_bound : RelationBound := by
  intro F _ _ _ ι G _ _ _ _ x n f g K hx h0 hF hn hg hι hr
  refine le_trans (tableProb_mono K fun H hH => small_of_relation x hx h0 K (n - f - g) H (by omega) hH) ?_
  exact small_relation_bound F ι G x n f g K hx h0 hF hn hg hι hr

end QuorumLock
