import Moulin.Proof.Window.GateDig

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window

variable (k : Cst)

lemma eDT_eq (d : Fin 11 → Fin 2) (t : Fin 3) :
    eDT d t = (((finProdFinEquiv (t, finFunctionFinEquiv d) : Fin (3 * 2 ^ 11)) : ℕ) : ℤ) := by
  rw [finProdFinEquiv_apply_val, finFunctionFinEquiv_apply]
  unfold eDT
  push_cast
  simp only [mul_comm]

lemma sum_eDT (F : ℤ → ℝ) : ∑ d : Fin 11 → Fin 2, ∑ t : Fin 3, F (eDT d t) =
    ∑ e : Fin (3 * 2 ^ 11), F ((e : ℕ) : ℤ) := by
  simp only [eDT_eq]
  rw [sum_comm]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  exact Equiv.sum_comp finFunctionFinEquiv (fun x => F (((finProdFinEquiv (t, x) : Fin (3 * 2 ^ 11)) : ℕ) : ℤ))

noncomputable def piI (d : Fin 11 → Fin 2) (t : Fin 3) : ℝ :=
  (∏ i, if d i = 1 then pI k i else 1 - pI k i) * tI k t

lemma pI_pos (i : Fin 11) : 0 < pI k i := by unfold pI; positivity
lemma pI_lt (i : Fin 11) : pI k i < 1 := by
  unfold pI; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (k.lam * 2 ^ (31 + i.val))]
lemma tI_pos (t : Fin 3) : 0 < tI k t := by unfold tI xI; positivity

lemma piI_eq (d : Fin 11 → Fin 2) (t : Fin 3) :
    piI k d t = Cdig k * Real.exp (-(k.lam * 2 ^ 31 * (eDT d t : ℝ))) := by
  have hb : ∀ i, (if d i = 1 then pI k i else 1 - pI k i) =
      (1 - pI k i) * Real.exp (-(k.lam * 2 ^ 31 * (2 ^ i.val * ((d i : ℕ) : ℝ)))) := by
    intro i
    have hE := Real.exp_pos (k.lam * 2 ^ (31 + i.val))
    rcases Fin.exists_fin_two.mp ⟨d i, rfl⟩ with h0 | h1
    · simp [h0]
    · rw [h1, if_pos rfl]
      unfold pI
      have : k.lam * 2 ^ 31 * (2 ^ i.val * (((1 : Fin 2) : ℕ) : ℝ)) = k.lam * 2 ^ (31 + i.val) := by
        simp [pow_add]; ring
      rw [this, Real.exp_neg]
      field_simp
      ring
  have ht : tI k t = tI k 0 * Real.exp (-(k.lam * 2 ^ 31 * (2 ^ 11 * ((t : ℕ) : ℝ)))) := by
    unfold tI xI
    have : -(k.lam * 2 ^ 31 * (2 ^ 11 * ((t : ℕ) : ℝ))) = ((t : ℕ) : ℝ) * -(k.lam * 2 ^ 42) := by ring
    rw [this, Real.exp_nat_mul]
    simp only [Fin.val_zero, pow_zero]
    ring
  unfold piI Cdig
  rw [prod_congr rfl fun i _ => hb i, prod_mul_distrib, ht, ← Real.exp_sum]
  have he : Real.exp (-(k.lam * 2 ^ 31 * (eDT d t : ℝ))) =
      Real.exp (∑ x : Fin 11, -(k.lam * 2 ^ 31 * (2 ^ x.val * ((d x : ℕ) : ℝ)))) *
        Real.exp (-(k.lam * 2 ^ 31 * (2 ^ 11 * ((t : ℕ) : ℝ)))) := by
    rw [← Real.exp_add]
    congr 1
    unfold eDT
    push_cast
    rw [mul_add, mul_sum, neg_add, ← sum_neg_distrib]
    norm_num
  rw [he]
  ring

end Moulin.Proof.Window
