import LowerBounds.Votes.Witness.Search
/-! The chance of a search. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

theorem ext_insert {P Y : Type} [DecidableEq P] (D : Finset P) (φ : P → Y) {v : P} (hv : v ∉ D) (y : Y) (F : P → Y) :
    ext (insert v D) (Function.update φ v y) F ↔ ext D φ F ∧ F v = y := by
  unfold ext
  constructor
  · intro h
    refine ⟨fun u hu => ?_, by simpa using h v (mem_insert_self _ _)⟩
    have := h u (mem_insert_of_mem hu)
    rwa [Function.update_of_ne (fun e : u = v => hv (e ▸ hu))] at this
  · rintro ⟨h1, h2⟩ u hu
    rcases mem_insert.1 hu with rfl | hu'
    · simpa using h2
    · rw [Function.update_of_ne (fun e : u = v => hv (e ▸ hu'))]; exact h1 u hu'

theorem search {Party S P Y C : Type} [Fintype P] [Fintype Y] [DecidableEq P] (st : Party → S) (pt : C → P) (p : Y) :
    ∀ (T : Adv Party S P Y C) (q r : ℕ), T.Bnd q r → ∀ (D : Finset P) (φ : P → Y), (∀ v ∈ D, φ v ≠ p) →
    ((univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F T).card : ℝ) * Fintype.card Y ≤
      (q + 1) * (univ.filter fun F : P → Y => ext D φ F).card := by
  intro T
  induction T with
  | out c =>
    intro q r _ D φ hφ
    by_cases hc : pt c ∈ D
    · have : (univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (Adv.out c)) = ∅ := by
        apply filter_eq_empty_iff.2
        rintro F - ⟨h1, h2⟩
        exact hφ _ hc (by rw [← h1 _ hc]; exact h2)
      rw [this]; simp; positivity
    · have e : (univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (Adv.out c)) =
          univ.filter fun F : P → Y => ext D φ F ∧ F (pt c) = p := rfl
      rw [e, fiber_ext D φ hc p]
      have : (0:ℝ) ≤ (univ.filter fun F : P → Y => ext D φ F).card := Nat.cast_nonneg _
      nlinarith [show (0:ℝ) ≤ q by positivity]
  | rd i k ih =>
    intro q r h D φ hφ
    exact ih (st i) q (r - 1) (h.2 _) D φ hφ
  | call v k ih =>
    intro q r h D φ hφ
    have hq : 0 < q := h.1
    have hk : ∀ y, (k y).Bnd (q - 1) r := h.2
    have hq' : ((q - 1 : ℕ) : ℝ) + 1 = q := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    by_cases hv : v ∈ D
    · have e : (univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (Adv.call v k)) =
          univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (k (φ v)) := by
        ext F; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and]
        show (ext D φ F ∧ (F v = p ∨ Adv.hit st pt p F (k (F v)))) ↔ _
        constructor
        · rintro ⟨h1, h2⟩
          rw [h1 v hv] at h2
          exact ⟨h1, h2.resolve_left (hφ v hv)⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (by rw [h1 v hv]; exact h2)⟩
      rw [e]
      refine (ih (φ v) (q - 1) r (hk _) D φ hφ).trans ?_
      rw [hq']
      have : (0:ℝ) ≤ (univ.filter fun F : P → Y => ext D φ F).card := Nat.cast_nonneg _
      nlinarith
    ·
      have hsub : (univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (Adv.call v k)) ⊆
          (univ.filter fun F : P → Y => ext D φ F ∧ F v = p) ∪
            (univ.filter fun F : P → Y => ext D φ F ∧ F v ≠ p ∧ Adv.hit st pt p F (k (F v))) := by
        intro F hF
        rw [mem_filter] at hF
        rw [mem_union, mem_filter, mem_filter]
        have hF2 : F v = p ∨ Adv.hit st pt p F (k (F v)) := hF.2.2
        simp only [mem_univ, true_and]
        by_cases hp : F v = p
        · exact Or.inl ⟨hF.2.1, hp⟩
        · exact Or.inr ⟨hF.2.1, hp, hF2.resolve_left hp⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have hfib : ((univ.filter fun F : P → Y => ext D φ F ∧ F v ≠ p ∧ Adv.hit st pt p F (k (F v))).card : ℝ) =
          ∑ y : Y, ((univ.filter fun F : P → Y => ext D φ F ∧ F v = y ∧ y ≠ p ∧
            Adv.hit st pt p F (k y)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise (f := fun F : P → Y => F v) (t := univ) (fun _ _ => mem_univ _)]
        push_cast
        apply sum_congr rfl; intro y _
        congr 2; ext F; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, rfl⟩; exact ⟨h1, rfl, h2, h3⟩
        · rintro ⟨h1, rfl, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, rfl⟩
      have hterm : ∀ y : Y, ((univ.filter fun F : P → Y => ext D φ F ∧ F v = y ∧ y ≠ p ∧
            Adv.hit st pt p F (k y)).card : ℝ) * Fintype.card Y ≤
          q * (univ.filter fun F : P → Y => ext D φ F ∧ F v = y).card := by
        intro y
        by_cases hy : y = p
        · have : (univ.filter fun F : P → Y => ext D φ F ∧ F v = y ∧ y ≠ p ∧ Adv.hit st pt p F (k y)) = ∅ := by
            apply filter_eq_empty_iff.2; rintro F - ⟨-, -, h, -⟩; exact h hy
          rw [this]; simp; positivity
        · have hφ' : ∀ u ∈ insert v D, Function.update φ v y u ≠ p := by
            intro u hu
            rcases mem_insert.1 hu with rfl | hu'
            · simpa using hy
            · rw [Function.update_of_ne (fun e : u = v => hv (e ▸ hu'))]; exact hφ u hu'
          have := ih y (q - 1) r (hk y) (insert v D) (Function.update φ v y) hφ'
          rw [hq'] at this
          have e1 : (univ.filter fun F : P → Y => ext (insert v D) (Function.update φ v y) F ∧
              Adv.hit st pt p F (k y)) = univ.filter fun F : P → Y => ext D φ F ∧ F v = y ∧ y ≠ p ∧
                Adv.hit st pt p F (k y) := by
            ext F; simp only [mem_filter, mem_univ, true_and, ext_insert D φ hv]; tauto
          have e2 : (univ.filter fun F : P → Y => ext (insert v D) (Function.update φ v y) F) =
              univ.filter fun F : P → Y => ext D φ F ∧ F v = y := by
            ext F; simp only [mem_filter, mem_univ, true_and, ext_insert D φ hv]
          rw [e1, e2] at this; exact this
      have hsumy : ∑ y : Y, ((univ.filter fun F : P → Y => ext D φ F ∧ F v = y).card : ℝ) =
          (univ.filter fun F : P → Y => ext D φ F).card := by
        rw [card_eq_sum_card_fiberwise (s := univ.filter fun F : P → Y => ext D φ F)
          (f := fun F : P → Y => F v) (t := univ) (fun _ _ => mem_univ _)]
        push_cast
        apply sum_congr rfl; intro y _; congr 2; ext F; simp
      have h0 := fiber_ext D φ hv p
      have hY : (0:ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
      have h1' : ((univ.filter fun F : P → Y => ext D φ F ∧ Adv.hit st pt p F (Adv.call v k)).card : ℝ) ≤
          (univ.filter fun F : P → Y => ext D φ F ∧ F v = p).card +
            (univ.filter fun F : P → Y => ext D φ F ∧ F v ≠ p ∧ Adv.hit st pt p F (k (F v))).card := by
        exact_mod_cast h1
      have h2 := mul_le_mul_of_nonneg_right h1' hY
      rw [add_mul, h0, hfib, sum_mul] at h2
      have h3 : ∑ y : Y, ((univ.filter fun F : P → Y => ext D φ F ∧ F v = y ∧ y ≠ p ∧
            Adv.hit st pt p F (k y)).card : ℝ) * Fintype.card Y ≤
          q * (univ.filter fun F : P → Y => ext D φ F).card := by
        rw [← hsumy, mul_sum]; exact sum_le_sum fun y _ => hterm y
      linarith

end
end LowerBounds.Votes.Cert
