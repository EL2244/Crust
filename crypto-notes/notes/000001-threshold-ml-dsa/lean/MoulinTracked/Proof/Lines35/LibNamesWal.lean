import MoulinTracked.Proof.Lines35.LibNamesTrA

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma chi_sum (σ σ' : Fin XS → Bool) :
    ∑ T : Finset (Fin XS), chiT σ T * chiT σ' T = if σ = σ' then (2 : ℝ) ^ XS else 0 := by
  have e : ∑ T : Finset (Fin XS), chiT σ T * chiT σ' T = ∏ x, (1 + sgn σ x * sgn σ' x) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun T _ => by rw [chiT, chiT, prod_mul_distrib]
  rw [e]
  split_ifs with h
  · subst h
    rw [prod_congr rfl (g := fun _ => (2 : ℝ)) fun x _ => by unfold sgn; split <;> norm_num]
    simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ x) ?_
    unfold sgn
    cases h1 : σ x <;> cases h2 : σ' x <;> simp_all

lemma walsh (ψ : (Fin XS → Bool) → ℝ) (σ : Fin XS → Bool) :
    ψ σ = ∑ T : Finset (Fin XS), chiT σ T * ((∑ σ', chiT σ' T * ψ σ') / 2 ^ XS) := by
  have : ∑ T : Finset (Fin XS), chiT σ T * ((∑ σ', chiT σ' T * ψ σ') / 2 ^ XS) =
      (∑ σ', (∑ T : Finset (Fin XS), chiT σ T * chiT σ' T) * ψ σ') / 2 ^ XS := by
    simp only [sum_mul, ← mul_div_assoc, ← sum_div, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [this]
  simp only [chi_sum, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  field_simp

lemma chi_bB (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (s : Pt → Bool) (a : ι) (T : Finset (Fin XS)) :
    chiT (G.bB A s a) T = chiT (A a) T * ∏ x ∈ T, sgn s (G.pt a x) := by
  unfold chiT
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by unfold sgn PLines.bB; exact sgn_beq _ _

lemma prod_inc (S : Sub ι XS) (g : ι → Fin XS → ℝ) : ∏ a, ∏ x ∈ S a, g a x = ∏ e ∈ inc S, g e.1 e.2 := by
  rw [inc, prod_filter, ← univ_product_univ, prod_product]
  exact prod_congr rfl fun a _ => by rw [← prod_filter]; congr 1; ext x; simp

lemma sum_pts (G : PLines ι Pt XS) (S : Sub ι XS) :
    ∑ s : Pt → Bool, ∏ a, ∏ x ∈ S a, sgn s (G.pt a x) =
      if EvenS G S then (Fintype.card (Pt → Bool) : ℝ) else 0 := by
  have e : ∀ s : Pt → Bool, ∏ a, ∏ x ∈ S a, sgn s (G.pt a x) =
      ∏ p, (fun b : Bool => (if b then (1 : ℝ) else -1) ^ dg G S p) (s p) := by
    intro s
    rw [prod_inc S fun a x => sgn s (G.pt a x), ← prod_fiberwise_of_maps_to (t := univ) (g := fun e => G.pt e.1 e.2)
      fun _ _ => mem_univ _]
    refine prod_congr rfl fun p _ => ?_
    rw [prod_congr rfl (g := fun _ => sgn s p) fun e he => by rw [(mem_filter.1 he).2], prod_const]
    rfl
  rw [sum_congr rfl fun s _ => e s, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun p (b : Bool) => (if b then (1 : ℝ) else -1) ^ dg G S p)]
  split_ifs with h
  · rw [prod_congr rfl (g := fun _ => (2 : ℝ)) fun p _ => by
      have : Even (dg G S p) := h p
      simp [this.neg_one_pow]]
    simp
  · obtain ⟨p, hp⟩ := not_forall.1 h
    refine prod_eq_zero (mem_univ p) ?_
    have : Odd (dg G S p) := Nat.not_even_iff_odd.1 hp
    simp [this.neg_one_pow]

abbrev Th (ι Pt : Type) := (Pt → Bool) × (ι → Bool) × (ι → Bool)

theorem walsh_prod (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (φ : ι → LCoin XS → ℝ) :
    ∑ θ : Th ι Pt, (1 / (Fintype.card (Th ι Pt) : ℝ)) * ∏ a, φ a (G.bB A θ.1 a, θ.2.1 a, θ.2.2 a) =
      ∑ S ∈ univ.filter (EvenS G), chiS A S *
        ∏ a, ((∑ ω : LCoin XS, chiT ω.1 (S a) * φ a ω) / (Fintype.card (LCoin XS) : ℝ)) := by
  set c : ι → Finset (Fin XS) → ℝ := fun a T =>
    (∑ ω : LCoin XS, chiT ω.1 T * φ a ω) / (Fintype.card (LCoin XS) : ℝ) with hc
  have h1 : ∀ (B : ι → Fin XS → Bool), ∑ e : (ι → Bool) × (ι → Bool), ∏ a, φ a (B a, e.1 a, e.2 a) =
      ∏ a, ∑ e : Bool × Bool, φ a (B a, e.1, e.2) := by
    intro B
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact ((Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)).sum_comp
      (fun e : (ι → Bool) × (ι → Bool) => ∏ a, φ a (B a, e.1 a, e.2 a))).symm
  have h2 : ∀ a (σ : Fin XS → Bool), ∑ e : Bool × Bool, φ a (σ, e.1, e.2) = 4 * ∑ T, chiT σ T * c a T := by
    intro a σ
    rw [walsh (fun σ => ∑ e : Bool × Bool, φ a (σ, e.1, e.2)) σ, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have : (Fintype.card (LCoin XS) : ℝ) = 2 ^ XS * 4 := by simp [LCoin]
    simp only [hc, this]
    rw [Fintype.sum_prod_type (f := fun ω : LCoin XS => chiT ω.1 T * φ a ω)]
    simp only [mul_sum]
    field_simp
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [h1, h2, prod_mul_distrib, prod_const, card_univ, prod_univ_sum, Fintype.piFinset_univ, chi_bB]
  rw [← mul_sum, sum_comm, sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [mul_assoc, ← mul_sum, ← sum_mul]
  rw [sum_pts]
  have e : (Fintype.card (Th ι Pt) : ℝ) = Fintype.card (Pt → Bool) * 4 ^ Fintype.card ι := by
    simp only [Th, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, prod_const, card_univ]
    push_cast
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have : (Fintype.card (Pt → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs
  · rw [e, chiS]; field_simp; rfl
  · simp

end MoulinTracked.Proof.Signs35.Names
