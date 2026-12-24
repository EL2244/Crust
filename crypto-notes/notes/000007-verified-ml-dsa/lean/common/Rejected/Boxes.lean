import Rejected.Fourier
import Rejected.BoxesAux
open Finset Real
namespace Rejected
noncomputable section
open Classical

/-- Lemma 1 for intervals R j inside C j and P i inside S i. -/
theorem boxes {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S P : I → Finset (ZMod q)) (hS : ∀ i, IsIval (S i)) (hP : ∀ i, IsIval (P i)) (hPS : ∀ i, P i ⊆ S i)
    (hlen : ∀ i, 3 * b ≤ (S i).card)
    (C R : J → Finset (ZMod q)) (hC : ∀ j, IsIval (C j)) (hR : ∀ j, IsIval (R j)) (hRC : ∀ j, R j ⊆ C j)
    (hlen' : ∀ j, (C j).Nonempty → 3 * a ≤ (C j).card) (A : J → I → ZMod q) :
    ∑ β : I → Bool, ∑ γ : J → Bool,
      |prob (Fintype.piFinset S) (fun y => (∀ i, β i = decide (y i ∉ P i)) ∧
          ∀ j, app A y j ∈ C j ∧ γ j = decide (app A y j ∉ R j))
        - (∏ i, (if β i then ((S i).card : ℝ) - (P i).card else (P i).card) / (S i).card)
          * ∏ j, (if γ j then ((C j).card : ℝ) - (R j).card else (R j).card) / q|
      ≤ Delta a b A * ∏ j, ((C j).card : ℝ) / q := by
  have hne : ∀ i, (S i).Nonempty := fun i => by
    have h1 : (0 : ℝ) < (S i).card := by have := hlen i; linarith
    exact card_pos.1 (by exact_mod_cast h1)
  have key := fourier_bound q I J Bool Bool a b ha hb S (fun i => Boxes.fam (S i) (P i)) hne
    (fun i β x hx => Boxes.fam_zero (hPS i) β x hx)
    (fun i x => by rw [Boxes.norm_fam_sum (hPS i)]; split_ifs <;> norm_num)
    (fun i => Boxes.tv_fam_le (hS i) (hP i) (hPS i) hb fun _ => hlen i)
    (fun j => Boxes.fam (C j) (R j)) (fun j => ((C j).card : ℝ))
    (fun j => Boxes.norm_fam_sum2 (hRC j))
    (fun j => Boxes.tv_fam_le (hC j) (hR j) (hRC j) ha (hlen' j)) A 0
  refine le_trans (le_of_eq ?_) key
  refine sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
  have e1 : mean (Fintype.piFinset S) (fun y => (∏ i, Boxes.fam (S i) (P i) (β i) (y i))
      * ∏ j, Boxes.fam (C j) (R j) (γ j) (app A y j - (0 : J → ZMod q) j))
      = (prob (Fintype.piFinset S) (fun y => (∀ i, β i = decide (y i ∉ P i)) ∧
          ∀ j, app A y j ∈ C j ∧ γ j = decide (app A y j ∉ R j)) : ℝ) := by
    apply Boxes.mean_ite
    intro y hy
    have hy' : ∀ i, y i ∈ S i := Fintype.mem_piFinset.1 hy
    simp only [Pi.zero_apply, sub_zero]
    unfold Boxes.fam
    rw [Boxes.prod_ind (fun i => Boxes.part (S i) (P i) (β i)) y,
      Boxes.prod_ind (fun j => Boxes.part (C j) (R j) (γ j)) (app A y)]
    have a1 : (∀ i, y i ∈ Boxes.part (S i) (P i) (β i)) ↔ ∀ i, β i = decide (y i ∉ P i) :=
      forall_congr' fun i => by rw [Boxes.mem_part (hPS i)]; exact ⟨fun h => h.2, fun h => ⟨hy' i, h⟩⟩
    have a2 : (∀ j, app A y j ∈ Boxes.part (C j) (R j) (γ j)) ↔
        ∀ j, app A y j ∈ C j ∧ γ j = decide (app A y j ∉ R j) :=
      forall_congr' fun j => Boxes.mem_part (hRC j) _ _
    by_cases h1 : ∀ i, β i = decide (y i ∉ P i) <;>
      by_cases h2 : ∀ j, app A y j ∈ C j ∧ γ j = decide (app A y j ∉ R j)
    · rw [if_pos (a1.2 h1), if_pos (a2.2 h2), if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg (fun h => h2 (a2.1 h)), mul_zero]; exact (if_neg (fun h => h2 h.2)).symm
    · rw [if_neg (fun h => h1 (a1.1 h)), zero_mul]; exact (if_neg (fun h => h1 h.1)).symm
    · rw [if_neg (fun h => h1 (a1.1 h)), zero_mul]; exact (if_neg (fun h => h1 h.1)).symm
  have e2 : mean (Fintype.piFinset S) (fun y => ∏ i, Boxes.fam (S i) (P i) (β i) (y i))
      = ((∏ i, (if β i then ((S i).card : ℝ) - (P i).card else (P i).card) / (S i).card : ℝ) : ℂ) := by
    rw [Boxes.mean_pi S (fun i => Boxes.fam (S i) (P i) (β i)), Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    unfold Boxes.fam
    rw [Boxes.sum_ind (Boxes.part_subset (hPS i) _), ← Boxes.card_part (hPS i)]
    push_cast; rfl
  have e3 : mean univ (fun U : J → ZMod q => ∏ j, Boxes.fam (C j) (R j) (γ j) (U j))
      = ((∏ j, (if γ j then ((C j).card : ℝ) - (R j).card else (R j).card) / q : ℝ) : ℂ) := by
    rw [← Fintype.piFinset_univ, Boxes.mean_pi (fun _ => univ) (fun j => Boxes.fam (C j) (R j) (γ j)),
      Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    unfold Boxes.fam
    rw [Boxes.sum_ind (subset_univ _), ← Boxes.card_part (hRC j), card_univ, ZMod.card]
    push_cast; rfl
  rw [e1, e2, e3, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The preimage of h under HighBits. -/
def cell (γ2 : ℕ) (h : Zq) : Finset Zq := univ.filter fun r => highBits γ2 r = h

/-- The errors of `boxes` sum to one over all values of w1. -/
theorem sum_cells (γ2 k : ℕ) : ∑ w1 : Vec k, ∏ j, ((cell γ2 (w1 j)).card : ℝ) / q = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h1 : ∑ h : Zq, ((cell γ2 h).card : ℝ) / q = 1 := by
    rw [← sum_div, div_eq_one_iff_eq hq]
    have := card_eq_sum_card_fiberwise (s := (univ : Finset Zq)) (t := (univ : Finset Zq))
      (f := highBits γ2) (fun x _ => mem_univ _)
    rw [card_univ, ZMod.card] at this
    unfold cell
    exact_mod_cast this.symm
  have h2 := prod_univ_sum (fun _ : Idx k => (univ : Finset Zq)) (fun _ h => ((cell γ2 h).card : ℝ) / q)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_congr rfl fun _ _ => h1, prod_const_one]

end
end Rejected
