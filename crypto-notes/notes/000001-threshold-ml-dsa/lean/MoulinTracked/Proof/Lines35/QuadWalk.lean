import MoulinTracked.Proof.Lines35.LibNamesDefs
import MoulinTracked.Proof.Lines35.QuadGauss

open Matrix Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS D : ℕ}
variable (G : PLines ι Pt XS) (a : ι → Fin XS → ℝ)

noncomputable def Em : Matrix (ι × Fin XS) Pt ℝ := fun e P => if G.pt e.1 e.2 = P then 1 else 0
noncomputable def Names : Matrix (ι × Fin XS) (ι × Fin XS) ℝ :=
  fun e e' => if e.1 = e'.1 then if e.2 = e'.2 then 0 else a e.1 e.2 * a e'.1 e'.2 else 0
noncomputable def Jm : Matrix Pt Pt ℝ := (Em G)ᵀ * Names a * Em G
noncomputable def Bm : Matrix (ι × Fin XS) (ι × Fin XS) ℝ :=
  fun e e' => if e.2 ≠ e'.2 ∧ G.pt e.1 e'.2 = G.pt e'.1 e'.2 then a e.1 e.2 * a e.1 e'.2 else 0
noncomputable def us (l : ι) : ℝ := ∑ k, a l k ^ 2

variable {G a}

lemma Em_mulVec (x : Pt → ℝ) (e : ι × Fin XS) : (Em G *ᵥ x) e = x (G.pt e.1 e.2) := by
  simp [Em, mulVec, dotProduct]

lemma Nm_mulVec (y : ι × Fin XS → ℝ) (e : ι × Fin XS) :
    (Names a *ᵥ y) e = a e.1 e.2 * (∑ k, a e.1 k * y (e.1, k) - a e.1 e.2 * y e) := by
  simp only [Names, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, if_true]
  rw [← add_sum_erase _ _ (mem_univ e.2), ← add_sum_erase _ _ (mem_univ e.2), if_pos rfl, add_sub_cancel_left, zero_add,
    mul_sum]
  exact sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk).symm]; ring

lemma Jm_symm : (Jm G a)ᵀ = Jm G a := by
  have : (Names a)ᵀ = Names a := by
    ext e e'; simp only [Names, transpose_apply, eq_comm (a := e'.1), eq_comm (a := e'.2), mul_comm]
  rw [Jm, transpose_mul, transpose_mul, transpose_transpose, this, Matrix.mul_assoc]

lemma Jm_diag (hG : Geo8 G D) (P : Pt) : Jm G a P P = 0 := by
  simp only [Jm, mul_apply, transpose_apply, sum_mul]
  refine sum_eq_zero fun e' _ => sum_eq_zero fun e _ => ?_
  unfold Em Names
  by_cases h1 : G.pt e.1 e.2 = P
  · by_cases h4 : G.pt e'.1 e'.2 = P
    · simp [hG.pos _ _ _ _ (h1.trans h4.symm)]
    · simp [h4]
  · simp [h1]

lemma Jm_nonneg (ha : ∀ l k, 0 ≤ a l k) (P P' : Pt) : 0 ≤ Jm G a P P' := by
  simp only [Jm, mul_apply, transpose_apply, sum_mul]
  refine sum_nonneg fun e' _ => sum_nonneg fun e _ => ?_
  have := ha e.1 e.2; have := ha e'.1 e'.2
  unfold Em Names
  split_ifs <;> positivity

lemma Jm_mulVec (x : Pt → ℝ) (P : Pt) : (Jm G a *ᵥ x) P = ∑ l, ∑ k, if G.pt l k = P then
    a l k * (∑ j, a l j * x (G.pt l j) - a l k * x (G.pt l k)) else 0 := by
  rw [Jm, ← mulVec_mulVec, ← mulVec_mulVec]
  show ∑ e, Em G e P * (Names a *ᵥ Em G *ᵥ x) e = _
  simp only [Nm_mulVec, Em_mulVec, Fintype.sum_prod_type]
  simp only [Em, ite_mul, one_mul, zero_mul]

lemma qf_Jm (ζ : Pt → Bool) : qf (Jm G a) (sgn ζ) = ∑ l, ((∑ k, a l k * sgn ζ (G.pt l k)) ^ 2 - us a l) := by
  rw [qf, Jm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, Nm_mulVec, Em_mulVec, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_two, sum_mul, us, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : sgn ζ (G.pt l k) ^ 2 = 1 := by unfold sgn; split <;> norm_num
  linear_combination (-(a l k ^ 2)) * this

lemma Bm_eq (hG : Geo8 G D) : Names a * (Em G * (Em G)ᵀ) = Bm G a := by
  ext e e'
  have h : ∀ d, (Em G * (Em G)ᵀ) d e' = if G.pt d.1 d.2 = G.pt e'.1 e'.2 then 1 else 0 := fun d => by
    simp [Em, mul_apply, eq_comm]
  rw [mul_apply, sum_eq_single (e.1, e'.2)]
  · simp only [h, Names, Bm]; by_cases h1 : e.2 = e'.2 <;> simp [h1]
  · intro d _ hd
    rw [h, Names]
    by_cases h1 : e.1 = d.1
    · rw [if_neg (c := G.pt d.1 d.2 = _) fun h3 => hd (Prod.ext h1.symm (hG.pos _ _ _ _ h3)), mul_zero]
    · rw [if_neg h1, zero_mul]
  · simp

lemma trace_Jm (hG : Geo8 G D) (n : ℕ) : (Jm G a ^ (n + 1)).trace = (Bm G a ^ (n + 1)).trace := by
  have h : Jm G a ^ (n + 1) = (Em G)ᵀ * (Bm G a ^ n * Names a * Em G) := by
    induction n with
    | zero => simp [Jm, Matrix.mul_assoc]
    | succ n ih => rw [pow_succ, ih, Jm, pow_succ, ← Bm_eq hG]; simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm, pow_succ, ← Bm_eq hG]
  simp only [Matrix.mul_assoc]

lemma turn (hG : Geo8 G D) {l m n : ι} {x y z : Fin XS} (h1 : G.pt l x = G.pt m x) (h2 : G.pt m y = G.pt n y)
    (h3 : G.pt n z = G.pt l z) (xy : x ≠ y) (yz : y ≠ z) : m = n := by
  by_contra h
  by_cases e1 : l = m
  · subst e1; exact h (hG.once _ _ _ _ yz h2 h3.symm)
  by_cases e2 : l = n
  · subst e2; exact h (hG.once _ _ _ _ xy h1.symm h2)
  exact xy (hG.tri _ _ _ _ _ _ e1 h e2 h1 h2 h3)

theorem trace_two (hG : Geo8 G D) : (Jm G a ^ 2).trace = ∑ l, (us a l ^ 2 - ∑ k, a l k ^ 4) := by
  rw [trace_Jm hG 1, show Bm G a ^ (1 + 1) = Bm G a * Bm G a from pow_two _]
  have e : ∀ e e', Bm G a e e' * Bm G a e' e =
      if e.1 = e'.1 then a e.1 e.2 ^ 2 * a e.1 e'.2 ^ 2 - if e.2 = e'.2 then a e.1 e.2 ^ 4 else 0 else 0 := by
    rintro ⟨l, k⟩ ⟨l', k'⟩
    simp only [Bm]
    by_cases h : l = l'
    · subst h
      by_cases h' : k = k'
      · subst h'; simp; ring
      · simp [h', Ne.symm h']; ring
    · rw [if_neg h]
      split_ifs with h1 h2 <;> try simp
      exact absurd (hG.once _ _ _ _ h1.1 h2.2.symm h1.2) h
  simp only [trace, Matrix.diag, mul_apply, e, Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
    if_true, sum_sub_distrib, us, pow_two (∑ _, _), sum_mul_sum]

theorem trace_three (hG : Geo8 G D) : (Jm G a ^ 3).trace ≤ ∑ l, us a l ^ 3 := by
  rw [trace_Jm hG 2, show Bm G a ^ (2 + 1) = Bm G a * (Bm G a * Bm G a) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  have e : ∀ e1 e2 e3, Bm G a e1 e2 * (Bm G a e2 e3 * Bm G a e3 e1) ≤ if e1.1 = e2.1 then if e1.1 = e3.1 then
      a e1.1 e1.2 ^ 2 * (a e1.1 e2.2 ^ 2 * a e1.1 e3.2 ^ 2) else 0 else 0 := by
    rintro ⟨l1, k1⟩ ⟨l2, k2⟩ ⟨l3, k3⟩
    by_cases h : (k1 ≠ k2 ∧ G.pt l1 k2 = G.pt l2 k2) ∧ (k2 ≠ k3 ∧ G.pt l2 k3 = G.pt l3 k3) ∧
        (k3 ≠ k1 ∧ G.pt l3 k1 = G.pt l1 k1)
    · obtain ⟨h1, h2, h3⟩ := h
      simp only [Bm, if_pos h1, if_pos h2, if_pos h3]
      obtain rfl := turn hG h1.2 h2.2 h3.2 h2.1 h3.1
      obtain rfl := turn hG h3.2 h1.2 h2.2 h1.1 h2.1
      simp only [if_true]
      exact le_of_eq (by ring)
    · have : Bm G a (l1, k1) (l2, k2) * (Bm G a (l2, k2) (l3, k3) * Bm G a (l3, k3) (l1, k1)) = 0 := by
        simp only [Bm]; split_ifs with h1 h2 h3 <;> try simp
        exact absurd ⟨h1, h2, h3⟩ h
      rw [this]; split_ifs <;> positivity
  simp only [trace, Matrix.diag, mul_apply, mul_sum]
  refine (sum_le_sum fun e1 _ => sum_le_sum fun e2 _ => sum_le_sum fun e3 _ => e e1 e2 e3).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul]
  exact sum_congr rfl fun l _ => by unfold us; ring

end MoulinTracked.Proof.Lines35.Quad
