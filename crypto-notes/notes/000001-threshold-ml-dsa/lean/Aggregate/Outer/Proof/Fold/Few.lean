import Aggregate.Outer.Proof.Fold.Line
import Aggregate.Outer.Proof.Fold.Samples

open Polynomial

namespace Aggregate.Iop

variable {E : Type} [Field E] {N T nz : ℕ}

noncomputable def tripleRel (p₁ p₂ p₃ : (E × E) × (Fin T → E[X])) : Fin T → E[X] :=
  fun t => (lin p₂.1 + lin p₁.1) * (p₃.2 t + p₁.2 t) + (lin p₃.1 + lin p₁.1) * (p₂.2 t + p₁.2 t)

theorem few_lin_natDegree (α : E × E) : (lin α).natDegree ≤ 1 := by
  unfold lin
  compute_degree

theorem tripleRel_natDegree {D : ℕ} {p₁ p₂ p₃ : (E × E) × (Fin T → E[X])}
    (h₁ : ∀ t, (p₁.2 t).natDegree ≤ D) (h₂ : ∀ t, (p₂.2 t).natDegree ≤ D)
    (h₃ : ∀ t, (p₃.2 t).natDegree ≤ D) (t : Fin T) :
    (tripleRel p₁ p₂ p₃ t).natDegree ≤ D + 1 := by
  have hm : ∀ (α β : E × E) (P Q : E[X]), P.natDegree ≤ D → Q.natDegree ≤ D →
      ((lin α + lin β) * (P + Q)).natDegree ≤ D + 1 := fun α β P Q hP hQ =>
    calc _ ≤ (lin α + lin β).natDegree + (P + Q).natDegree := natDegree_mul_le
      _ ≤ 1 + D := Nat.add_le_add
          (natDegree_add_le_of_degree_le (few_lin_natDegree α) (few_lin_natDegree β))
          (natDegree_add_le_of_degree_le hP hQ)
      _ = D + 1 := Nat.add_comm _ _
  exact natDegree_add_le_of_degree_le (hm _ _ _ _ (h₃ t) (h₁ t)) (hm _ _ _ _ (h₂ t) (h₁ t))

theorem tripleRel_ne_zero [CharP E 2] {p₁ p₂ p₃ : (E × E) × (Fin T → E[X])}
    (h : ¬ OnLine p₁ p₂ p₃) : ∃ t, tripleRel p₁ p₂ p₃ t ≠ 0 := by
  by_contra hc
  refine h fun t => ?_
  have h0 : tripleRel p₁ p₂ p₃ t = 0 := by
    by_contra h0
    exact hc ⟨t, h0⟩
  have := eq_neg_of_add_eq_zero_left h0
  rwa [CharTwo.neg_eq] at this

theorem sumAt_tripleRel [CharP E 2] {pt : Fin nz → E × E} {b₁ b₂ : Fin nz → E}
    {p₁ p₂ p₃ : (E × E) × (Fin T → E[X])} (h₁ : Consistent pt b₁ b₂ p₁.1 p₁.2)
    (h₂ : Consistent pt b₁ b₂ p₂.1 p₂.2) (h₃ : Consistent pt b₁ b₂ p₃.1 p₃.2) (s : Fin nz) :
    sumAt (pt s) (tripleRel p₁ p₂ p₃) = 0 := by
  have e : sumAt (pt s) (tripleRel p₁ p₂ p₃) =
      ((lin p₂.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) *
          (sumAt (pt s) p₃.2 + sumAt (pt s) p₁.2) +
        ((lin p₃.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) *
          (sumAt (pt s) p₂.2 + sumAt (pt s) p₁.2) := by
    simp only [sumAt, tripleRel, eval_add, eval_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, h₁ s, h₂ s, h₃ s]
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (b₁ s * ((lin p₂.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) +
    b₁ s * ((lin p₃.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) +
    ((lin p₂.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) *
      ((lin p₃.1).eval (pt s).1 + (lin p₁.1).eval (pt s).1) * b₂ s) * two

theorem pretenders_card [Fintype E] {D a L : ℕ} {xs : Fin N → E} {w : Fin (T + T) → Fin N → E}
    (hL : ∀ α, (listOf xs D (a + 1) (mix xs α w)).encard ≤ L) :
    ∃ S : Finset ((E × E) × (Fin T → E[X])),
      (∀ p, p ∈ S ↔ p ∈ pretenders xs D a w) ∧ S.card ≤ Fintype.card E ^ 2 * L := by
  classical
  have hfin : ∀ α, (listOf xs D (a + 1) (mix xs α w)).Finite := fun α =>
    Set.finite_of_encard_le_coe (hL α)
  let U : Finset ((E × E) × (Fin T → E[X])) :=
    Finset.univ.biUnion fun α : E × E => (hfin α).toFinset.image fun P => (α, P)
  refine ⟨U.filter (· ∈ pretenders xs D a w), fun p => ?_, ?_⟩
  · rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hp
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset]
    exact ⟨p.1, p.2, hp.1, rfl⟩
  · calc _ ≤ U.card := Finset.card_filter_le _ _
      _ ≤ ∑ α : E × E, ((hfin α).toFinset.image fun P => (α, P)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α : E × E, L := Finset.sum_le_sum fun α _ => Finset.card_image_le.trans (by
          have h := hL α
          rw [(hfin α).encard_eq_coe_toFinset_card] at h
          exact_mod_cast h)
      _ = Fintype.card E ^ 2 * L := by simp [Fintype.card_prod, sq]

theorem many_triples {ι : Type} (C : Finset ι) (on : ι → ι → ι → Prop) (K : ℕ)
    (Tr : Finset ((ι × ι) × ι))
    (hK : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Set.ncard {z | z ∈ C ∧ on x y z} ≤ K)
    (hTr : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ¬ on x y z → ((x, y), z) ∈ Tr) :
    C.card * (C.card - 1) * (C.card - K) ≤ Tr.card := by
  classical
  have key : (C.card - K) * C.offDiag.card ≤ (Tr.filter fun τ => τ.1 ∈ C.offDiag).card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := Prod.fst)
      (fun τ hτ => (Finset.mem_filter.mp hτ).2) _ ?_
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    have hon : (C.filter fun z => on x y z).card ≤ K := by
      have h := hK x hx y hy hne
      rwa [show {z | z ∈ C ∧ on x y z} = ↑(C.filter fun z => on x y z) by ext z; simp,
        Set.ncard_coe_finset] at h
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) fun z => on x y z
    calc C.card - K ≤ (C.filter fun z => ¬ on x y z).card := by omega
      _ ≤ _ := by
        refine Finset.card_le_card_of_injOn (fun z => ((x, y), z)) (fun z hz => ?_)
          (fun z _ z' _ h => (Prod.ext_iff.mp h).2)
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hTr x hx y hy z hz'.1 hz'.2, hxy⟩, rfl⟩)
  calc C.card * (C.card - 1) * (C.card - K) = (C.card - K) * C.offDiag.card := by
        rw [Finset.offDiag_card, Nat.mul_sub_one, Nat.mul_comm]
    _ ≤ _ := key
    _ ≤ Tr.card := Finset.card_filter_le _ _

theorem few_event_picks [Fintype E] {D a astar : ℕ} {xs : Fin N → E}
    {w : Fin (T + T) → Fin N → E} {pt : Fin nz → E × E} (h : FewEvent xs D a w astar pt) :
    ∃ (b₁ b₂ : Fin nz → E) (C : Finset ((E × E) × (Fin T → E[X]))), C.card = astar ∧
      (∀ p ∈ C, p ∈ pretenders xs D a w ∧ Consistent pt b₁ b₂ p.1 p.2) ∧
      ∀ p ∈ C, ∀ p' ∈ C, p.1 = p'.1 → p = p' := by
  classical
  obtain ⟨b₁, b₂, hb⟩ := h
  set A := {α : E × E | ∃ P, (α, P) ∈ pretenders xs D a w ∧ Consistent pt b₁ b₂ α P} with hA
  rw [Set.ncard_eq_toFinset_card' A] at hb
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hb
  have hex : ∀ α : E × E, ∃ P : Fin T → E[X], α ∈ B →
      (α, P) ∈ pretenders xs D a w ∧ Consistent pt b₁ b₂ α P := fun α => by
    by_cases hα : α ∈ B
    · obtain ⟨P, hP⟩ : α ∈ A := Set.mem_toFinset.mp (hBA hα)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose pick hpick using hex
  refine ⟨b₁, b₂, B.image fun α => (α, pick α), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun α β h => (Prod.ext_iff.mp h).1, hB]
  · intro p hp
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
    exact hpick α hα
  · intro p hp p' hp' h
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hp'
    obtain rfl : α = β := h
    rfl

theorem few_samples [Fintype E] {D : ℕ} {Q : Fin T → E[X]} (hdeg : ∀ t, (Q t).natDegree ≤ D + 1)
    (hQ : ∃ t, Q t ≠ 0) :
    Set.ncard {pt : Fin nz → E × E | ∀ s, sumAt (pt s) Q = 0} ≤
      ((D + T) * Fintype.card E) ^ nz := by
  obtain ⟨t, ht⟩ := hQ
  have h := ncard_sumAt_vanish_on (nz := nz) (fun h0 => ht (congrFun h0 t)) hdeg Finset.univ
  rw [show D + 1 + T - 1 = D + T by omega] at h
  simpa using h

theorem few_count (hline : FoldLineStmt) [Fintype E] [CharP E 2] {D a L astar : ℕ}
    {xs : Fin N → E} {w : Fin (T + T) → Fin N → E} (hxs : Function.Injective xs)
    (hL : ∀ α, (listOf xs D (a + 1) (mix xs α w)).encard ≤ L) :
    Set.ncard {pt : Fin nz → E × E | FewEvent xs D a w astar pt} *
        (astar * (astar - 1) * (astar - bigK (Fintype.card E) N)) ≤
      (Fintype.card E ^ 2 * L) ^ 3 * ((D + T) * Fintype.card E) ^ nz := by
  classical
  obtain ⟨S, hS, hScard⟩ := pretenders_card (a := a) hL
  let Tr := ((S ×ˢ S) ×ˢ S).filter fun τ => ¬ OnLine τ.1.1 τ.1.2 τ.2
  have hTr : Tr.card ≤ (Fintype.card E ^ 2 * L) ^ 3 :=
    calc Tr.card ≤ ((S ×ˢ S) ×ˢ S).card := Finset.card_filter_le _ _
      _ = S.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
      _ ≤ _ := Nat.pow_le_pow_left hScard 3
  rw [Set.ncard_eq_toFinset_card']
  refine le_trans (Finset.card_mul_le_card_mul (t := Tr)
    (fun (pt : Fin nz → E × E) τ => ∀ s, sumAt (pt s) (tripleRel τ.1.1 τ.1.2 τ.2) = 0)
    (n := ((D + T) * Fintype.card E) ^ nz) ?_ ?_) (Nat.mul_le_mul_right _ hTr)
  · intro pt hpt
    rw [Set.mem_toFinset] at hpt
    have hev : FewEvent xs D a w astar pt := hpt
    obtain ⟨b₁, b₂, C, hC, hCp, hCinj⟩ := few_event_picks hev
    rw [← hC]
    refine many_triples C OnLine _ _ (fun x hx y hy hne => ?_) (fun x hx y hy z hz hoff => ?_)
    · have h := hline E N T D a xs w x y hxs (hCp x hx).1 (hCp y hy).1
        fun h => hne (hCinj x hx y hy h)
      have hsub : {z | z ∈ C ∧ OnLine x y z} ⊆ {p | p ∈ pretenders xs D a w ∧ OnLine x y p} :=
        fun z hz => ⟨(hCp z hz.1).1, hz.2⟩
      have h' := (Set.encard_le_encard hsub).trans h
      rw [← (Set.finite_of_encard_le_coe h').cast_ncard_eq] at h'
      exact_mod_cast h'
    · rw [Finset.mem_bipartiteAbove]
      refine ⟨Finset.mem_filter.mpr ⟨?_, hoff⟩,
        sumAt_tripleRel (hCp x hx).2 (hCp y hy).2 (hCp z hz).2⟩
      simp only [Finset.mem_product, hS]
      exact ⟨⟨(hCp x hx).1, (hCp y hy).1⟩, (hCp z hz).1⟩
  · intro τ hτ
    obtain ⟨hmem, hoff⟩ := Finset.mem_filter.mp hτ
    simp only [Finset.mem_product, hS] at hmem
    refine le_trans ?_ (few_samples (nz := nz)
      (tripleRel_natDegree hmem.1.1.1.1 hmem.1.2.1.1 hmem.2.1.1) (tripleRel_ne_zero hoff))
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun pt hpt =>
      ((Finset.mem_bipartiteBelow _).mp (Finset.mem_coe.mp hpt)).2

theorem fold_few_of_line (hline : FoldLineStmt) : FoldFewStmt := by
  intro E _ _ _ N T D a nz L astar xs w hxs hL hK
  have hc := few_count (nz := nz) (astar := astar) hline hxs hL
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  have hqK : Fintype.card E ≤ bigK (Fintype.card E) N := le_max_left _ _
  have hq0 : (0 : ℚ) < Fintype.card E := by exact_mod_cast (by omega : 0 < Fintype.card E)
  have h1 : (1 : ℚ) < astar := by exact_mod_cast (by omega : 1 < astar)
  have h2 : (bigK (Fintype.card E) N : ℚ) < astar := by exact_mod_cast hK
  have hden : (0 : ℚ) < (astar : ℚ) * ((astar : ℚ) - 1) * ((astar : ℚ) - bigK (Fintype.card E) N) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hc' := (Nat.cast_le (α := ℚ)).mpr hc
  push_cast [Nat.cast_sub hK.le, Nat.cast_sub (by omega : 1 ≤ astar)] at hc'
  have hcard : (Fintype.card (Fin nz → E × E) : ℚ) =
      ((Fintype.card E : ℚ) * Fintype.card E) ^ nz := by simp
  unfold Compressed.chance eD rho
  rw [hcard, div_le_div_iff₀ (by positivity) hden, mul_assoc (_ ^ 3), ← mul_pow]
  convert hc' using 3
  field_simp

theorem fold_few : FoldFewStmt := fold_few_of_line fold_line

end Aggregate.Iop
