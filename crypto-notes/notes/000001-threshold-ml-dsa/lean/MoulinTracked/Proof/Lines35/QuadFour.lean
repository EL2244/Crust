import MoulinTracked.Proof.Lines35.QuadWalk
import MoulinTracked.Proof.Lines35.SharpCyc

open Matrix Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.Sharp

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS D : ℕ}
variable {G : PLines ι Pt XS} {a : ι → Fin XS → ℝ}

noncomputable def cw8 (a : ι → Fin XS → ℝ) (t : Cyc ι XS) : ℝ :=
  a t.1.2.2.2 t.2.1 * a t.1.1 t.2.1 * (a t.1.1 t.2.2.1 * a t.1.2.1 t.2.2.1) *
    (a t.1.2.1 t.2.2.2.1 * a t.1.2.2.1 t.2.2.2.1) * (a t.1.2.2.1 t.2.2.2.2 * a t.1.2.2.2 t.2.2.2.2)

noncomputable def meet (G : PLines ι Pt XS) (a : ι → Fin XS → ℝ) : ℝ :=
  ∑ l, ∑ k, a l k ^ 2 * ∑ l', if G.pt l k = G.pt l' k then a l' k ^ 2 else 0

lemma four_point (hG : Geo8 G D) (ha : ∀ l k, 0 ≤ a l k) (l1 l2 l3 l4 : ι) (k1 k2 k3 k4 : Fin XS) :
    Bm G a (l1, k1) (l2, k2) * (Bm G a (l2, k2) (l3, k3) * (Bm G a (l3, k3) (l4, k4) * Bm G a (l4, k4) (l1, k1))) ≤
      (if l1 = l2 then if l1 = l3 then if l1 = l4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 * (a l1 k3 ^ 2 * a l1 k4 ^ 2))
        else 0 else 0 else 0) +
      (if l1 = l2 then if k1 = k3 then if l3 = l4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 *
        ((if G.pt l1 k1 = G.pt l3 k1 then a l3 k1 ^ 2 else 0) * a l3 k4 ^ 2)) else 0 else 0 else 0) +
      (if l2 = l3 then if l1 = l4 then if k2 = k4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 *
        ((if G.pt l1 k2 = G.pt l2 k2 then a l2 k2 ^ 2 else 0) * a l2 k3 ^ 2)) else 0 else 0 else 0) +
      (if Closed G ((l1, l2, l3, l4), (k1, k2, k3, k4)) then cw8 a ((l1, l2, l3, l4), (k1, k2, k3, k4)) else 0) := by
  set A := (if l1 = l2 then if l1 = l3 then if l1 = l4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 * (a l1 k3 ^ 2 * a l1 k4 ^ 2))
        else 0 else 0 else 0 : ℝ) with hA
  set B := (if l1 = l2 then if k1 = k3 then if l3 = l4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 *
        ((if G.pt l1 k1 = G.pt l3 k1 then a l3 k1 ^ 2 else 0) * a l3 k4 ^ 2)) else 0 else 0 else 0 : ℝ) with hB
  set C := (if l2 = l3 then if l1 = l4 then if k2 = k4 then a l1 k1 ^ 2 * (a l1 k2 ^ 2 *
        ((if G.pt l1 k2 = G.pt l2 k2 then a l2 k2 ^ 2 else 0) * a l2 k3 ^ 2)) else 0 else 0 else 0 : ℝ) with hC
  set E := (if Closed G ((l1, l2, l3, l4), (k1, k2, k3, k4)) then cw8 a ((l1, l2, l3, l4), (k1, k2, k3, k4))
    else 0 : ℝ) with hE
  have A0 : 0 ≤ A := by rw [hA]; split_ifs <;> positivity
  have B0 : 0 ≤ B := by rw [hB]; split_ifs <;> positivity
  have C0 : 0 ≤ C := by rw [hC]; split_ifs <;> positivity
  have E0 : 0 ≤ E := by
    rw [hE]; split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ha _ _) (ha _ _)) (mul_nonneg (ha _ _) (ha _ _)))
        (mul_nonneg (ha _ _) (ha _ _))) (mul_nonneg (ha _ _) (ha _ _))
    · exact le_rfl
  by_cases h : (k1 ≠ k2 ∧ G.pt l1 k2 = G.pt l2 k2) ∧ (k2 ≠ k3 ∧ G.pt l2 k3 = G.pt l3 k3) ∧
      (k3 ≠ k4 ∧ G.pt l3 k4 = G.pt l4 k4) ∧ (k4 ≠ k1 ∧ G.pt l4 k1 = G.pt l1 k1)
  swap
  · have : Bm G a (l1, k1) (l2, k2) * (Bm G a (l2, k2) (l3, k3) * (Bm G a (l3, k3) (l4, k4) *
        Bm G a (l4, k4) (l1, k1))) = 0 := by
      simp only [Bm]; split_ifs with h1 h2 h3 h4 <;> try simp
      exact absurd ⟨h1, h2, h3, h4⟩ h
    rw [this]; positivity
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Bm, if_pos h1, if_pos h2, if_pos h3, if_pos h4]
  by_cases e12 : l1 = l2
  · subst e12
    obtain rfl := turn hG h2.2 h3.2 h4.2 h3.1 h4.1
    by_cases e13 : l1 = l3
    · subst e13
      have : A = a l1 k1 * a l1 k2 * (a l1 k2 * a l1 k3 * (a l1 k3 * a l1 k4 * (a l1 k4 * a l1 k1))) := by
        rw [hA]; simp only [if_true]; ring
      linarith
    · obtain rfl : k1 = k3 := by_contra fun hk => e13 (hG.once _ _ _ _ hk h4.2.symm h2.2)
      have : B = a l1 k1 * a l1 k2 * (a l1 k2 * a l1 k1 * (a l3 k1 * a l3 k4 * (a l3 k4 * a l3 k1))) := by
        rw [hB]; simp only [if_true, if_pos h2.2]; ring
      linarith
  by_cases e23 : l2 = l3
  · subst e23
    obtain rfl := turn hG h3.2 h4.2 h1.2 h4.1 h1.1
    obtain rfl : k2 = k4 := by_contra fun hk => e12 (hG.once _ _ _ _ hk h1.2 h3.2.symm)
    have : C = a l4 k1 * a l4 k2 * (a l2 k2 * a l2 k3 * (a l2 k3 * a l2 k2 * (a l4 k2 * a l4 k1))) := by
      rw [hC]; simp only [if_true, if_pos h1.2]; ring
    linarith
  have e34 : l3 ≠ l4 := fun e => e12 (turn hG (e ▸ h4.2) h1.2 h2.2 h1.1 h2.1)
  have e41 : l4 ≠ l1 := fun e => e23 (turn hG h1.2 h2.2 (e ▸ h3.2) h2.1 h3.1)
  have : E = a l1 k1 * a l1 k2 * (a l2 k2 * a l2 k3 * (a l3 k3 * a l3 k4 * (a l4 k4 * a l4 k1))) := by
    rw [hE, if_pos ⟨e41, e12, e23, e34, h4.2, h1.2, h2.2, h3.2⟩, cw8]; ring
  linarith

lemma meet_le (u : ι → ℝ) {m : ℝ} (h0 : ∀ l, 0 ≤ u l) (hu : ∀ l, u l ≤ m) :
    ∑ l, ∑ k, ∑ l', a l k ^ 2 * (u l * ((if G.pt l k = G.pt l' k then a l' k ^ 2 else 0) * u l')) ≤ m ^ 2 * meet G a := by
  simp only [meet, mul_sum]
  refine sum_le_sum fun l _ => sum_le_sum fun k _ => sum_le_sum fun l' _ => ?_
  have h1 : u l * u l' ≤ m ^ 2 := by rw [pow_two]; exact mul_le_mul (hu l) (hu l') (h0 l') ((h0 l).trans (hu l))
  have h2 : 0 ≤ a l k ^ 2 * (if G.pt l k = G.pt l' k then a l' k ^ 2 else 0) := by split_ifs <;> positivity
  nlinarith

theorem trace_four (hG : Geo8 G D) (ha : ∀ l k, 0 ≤ a l k) {m : ℝ} (hu : ∀ l, us a l ≤ m) :
    (Jm G a ^ 4).trace ≤ ∑ l, us a l ^ 4 + 2 * (m ^ 2 * meet G a) + ∑ t ∈ univ.filter (Closed G), cw8 a t := by
  rw [trace_Jm hG 3, show Bm G a ^ (3 + 1) = Bm G a * (Bm G a * (Bm G a * Bm G a)) by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  simp only [trace, Matrix.diag, mul_apply, mul_sum, Fintype.sum_prod_type]
  refine (sum_le_sum fun l1 _ => sum_le_sum fun k1 _ => sum_le_sum fun l2 _ => sum_le_sum fun k2 _ =>
    sum_le_sum fun l3 _ => sum_le_sum fun k3 _ => sum_le_sum fun l4 _ => sum_le_sum fun k4 _ =>
      four_point hG ha l1 l2 l3 l4 k1 k2 k3 k4).trans ?_
  have u0 : ∀ l, 0 ≤ us a l := fun l => sum_nonneg fun _ _ => sq_nonneg _
  have hm := meet_le (G := G) (a := a) (us a) u0 hu
  simp only [sum_add_distrib]
  rw [two_mul, ← add_assoc]
  refine add_le_add (add_le_add (add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) hm)) (le_trans (le_of_eq ?_) hm))
    (le_of_eq ?_)
  · simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul]
    exact sum_congr rfl fun l _ => by unfold us; ring
  · simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => ?_
    simp only [← mul_sum, ← sum_mul, us]
  · simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
    refine sum_congr rfl fun l _ => ?_
    simp only [← mul_sum]
    rw [← sum_mul, sum_comm, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun l' _ => by unfold us; ring
  · rw [sum_filter]
    let e : (ι × Fin XS × ι × Fin XS × ι × Fin XS × ι × Fin XS) ≃ Cyc ι XS :=
      ⟨fun q => ((q.1, q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.2.1), (q.2.1, q.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.2)),
        fun t => (t.1.1, t.2.1, t.1.2.1, t.2.2.1, t.1.2.2.1, t.2.2.2.1, t.1.2.2.2, t.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    rfl

end MoulinTracked.Proof.Lines35.Quad
