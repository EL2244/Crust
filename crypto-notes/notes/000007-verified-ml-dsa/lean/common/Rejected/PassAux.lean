import Rejected.Cells
import Rejected.BoxesProb
open Finset Real
namespace Rejected
noncomputable section
open Classical
namespace Pass

theorem prob_nonneg {α : Type} (s : Finset α) (p : α → Prop) : 0 ≤ prob s p := by
  unfold prob; positivity

theorem prob_eq_sum {α : Type} (s : Finset α) (p : α → Prop) :
    prob s p = (∑ x ∈ s, if p x then (1 : ℝ) else 0) / s.card := by
  unfold prob
  rw [← sum_filter]; simp

theorem mean_ofReal {α : Type} (s : Finset α) (f : α → ℝ) : mean s (fun x => (f x : ℂ)) = (avg s f : ℝ) := by
  unfold mean avg; push_cast; rfl

/-- Lemma 1 for a mask that is uniform on a box and real families. -/
theorem box1 {q : ℕ} [NeZero q] {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
    [i1 : DecidableEq I] [i2 : DecidableEq J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S : I → Finset (ZMod q)) (hS : ∀ i, IsIval (S i)) (hlen : ∀ i, b ≤ (S i).card)
    (G : J → C → ZMod q → ℝ) (m : J → ℝ) (h0 : ∀ j γ x, 0 ≤ G j γ x) (h1 : ∀ j, ∑ γ, ∑ x, G j γ x ≤ m j)
    (h2 : ∀ j, ∑ γ, tv (fun x => (G j γ x : ℂ)) ≤ 2 * m j / a) (A : J → I → ZMod q) (v : J → ZMod q) :
    ∑ γ : J → C, |avg (Fintype.piFinset S) (fun y => ∏ j, G j (γ j) (app A y j - v j))
        - avg univ (fun U : J → ZMod q => ∏ j, G j (γ j) (U j))| ≤ Delta a b A * ∏ j, (m j / q) := by
  obtain rfl : i1 = fun a b => propDecidable _ := Subsingleton.elim _ _
  obtain rfl : i2 = fun a b => propDecidable _ := Subsingleton.elim _ _
  have hpos : ∀ i, (0 : ℝ) < (S i).card := fun i => lt_of_lt_of_le hb (hlen i)
  have hne : ∀ i, (S i).Nonempty := fun i => card_pos.1 (by exact_mod_cast hpos i)
  have key := fourier_bound q I J Unit C a b ha hb S (fun i _ => Boxes.ind (S i)) hne
    (fun i β x hx => if_neg hx)
    (fun i x => by
      rw [Fintype.sum_unique]; unfold Boxes.ind; split_ifs
      · rw [norm_one]
      · rw [norm_zero]; exact zero_le_one)
    (fun i => by
      rw [Fintype.sum_unique]
      refine (Boxes.tv_ind (hS i)).trans ?_
      rw [le_div_iff₀ hb]; have := hlen i; linarith)
    (fun j γ x => (G j γ x : ℂ)) m
    (fun j => by
      refine le_of_eq_of_le ?_ (h1 j)
      refine sum_congr rfl fun γ _ => sum_congr rfl fun x _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 j γ x)])
    h2 A v
  refine le_trans ?_ key
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun β : I → Unit => ∑ γ : J → C,
      ‖mean (Fintype.piFinset S) (fun y => (∏ i, Boxes.ind (S i) (y i)) * ∏ j, (G j (γ j) (app A y j - v j) : ℂ))
        - mean (Fintype.piFinset S) (fun y => ∏ i, Boxes.ind (S i) (y i))
          * mean univ (fun U : J → ZMod q => ∏ j, (G j (γ j) (U j) : ℂ))‖)
      (fun β _ => sum_nonneg fun γ _ => norm_nonneg _) (mem_univ (fun _ => ())))
  refine sum_congr rfl fun γ _ => ?_
  have one : ∀ y ∈ Fintype.piFinset S, ∏ i, Boxes.ind (S i) (y i) = 1 := fun y hy =>
    prod_eq_one fun i _ => if_pos (Fintype.mem_piFinset.1 hy i)
  have e1 : mean (Fintype.piFinset S) (fun y => (∏ i, Boxes.ind (S i) (y i)) * ∏ j, (G j (γ j) (app A y j - v j) : ℂ))
      = (avg (Fintype.piFinset S) (fun y => ∏ j, G j (γ j) (app A y j - v j)) : ℝ) := by
    rw [← mean_ofReal]
    unfold mean
    congr 1
    refine sum_congr rfl fun y hy => ?_
    beta_reduce
    rw [one y hy, one_mul, Complex.ofReal_prod]
  have e2 : mean (Fintype.piFinset S) (fun y => ∏ i, Boxes.ind (S i) (y i)) = 1 := by
    unfold mean
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
    apply div_self
    rw [Fintype.card_piFinset, Nat.cast_ne_zero]
    exact prod_ne_zero_iff.2 fun i _ => (card_pos.2 (hne i)).ne'
  have e3 : mean univ (fun U : J → ZMod q => ∏ j, (G j (γ j) (U j) : ℂ))
      = (avg univ (fun U : J → ZMod q => ∏ j, G j (γ j) (U j)) : ℝ) := by
    rw [← mean_ofReal]
    unfold mean
    congr 1
    refine sum_congr rfl fun y hy => ?_
    beta_reduce
    rw [Complex.ofReal_prod]
  rw [e1, e2, e3, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end Pass
end
end Rejected
