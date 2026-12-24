import Rejected.FourierChar
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Fourier
variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]

theorem univ_prod_sum {R X : Type} [CommSemiring R] [Fintype X] (f : J → X → R) :
    ∏ j, ∑ x, f j x = ∑ κ : J → X, ∏ j, f j (κ j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The term of κ in the expansion. -/
def term (S : I → Finset (ZMod q)) (φ : I → ZMod q → ℂ) (g : J → ZMod q → ℂ) (A : J → I → ZMod q)
    (v κ : J → ZMod q) : ℂ :=
  (∏ j, ft (g j) (-κ j) / q) * e (∑ j, -(κ j * v j))
    * ∏ i, ft (φ i) (app (fun i j => A j i) κ i) / (S i).card

theorem box_sum (S : I → Finset (ZMod q)) (φ : I → ZMod q → ℂ) (h0 : ∀ i x, x ∉ S i → φ i x = 0)
    (u : I → ZMod q) :
    ∑ y ∈ Fintype.piFinset S, ∏ i, φ i (y i) * e (u i * y i) = ∏ i, ft (φ i) (u i) := by
  rw [← Finset.prod_univ_sum S (fun i t => φ i t * e (u i * t))]
  refine prod_congr rfl fun i _ => ?_
  unfold ft
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  rw [h0 i x hx, zero_mul]

theorem expansion (S : I → Finset (ZMod q)) (φ : I → ZMod q → ℂ) (h0 : ∀ i x, x ∉ S i → φ i x = 0)
    (g : J → ZMod q → ℂ) (A : J → I → ZMod q) (v : J → ZMod q) :
    mean (Fintype.piFinset S) (fun y => (∏ i, φ i (y i)) * ∏ j, g j (app A y j - v j))
      = ∑ κ, term S φ g A v κ := by
  have h1 : ∀ y : I → ZMod q, (∏ i, φ i (y i)) * ∏ j, g j (app A y j - v j)
      = ∑ κ : J → ZMod q, (∏ j, ft (g j) (-κ j) / q) * e (∑ j, -(κ j * v j))
          * ∏ i, φ i (y i) * e (app (fun i j => A j i) κ i * y i) := by
    intro y
    have : ∏ j, g j (app A y j - v j) = ∏ j, ∑ k, (ft (g j) (-k) / q) * e (k * (app A y j - v j)) :=
      prod_congr rfl fun j _ => inversion _ _
    rw [this, univ_prod_sum, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, ← e_sum, ← e_sum]
    have h2 : ∑ j, κ j * (app A y j - v j)
        = ∑ j, -(κ j * v j) + ∑ i, app (fun i j => A j i) κ i * y i := by
      unfold app
      simp only [sum_mul]
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_sum, sub_eq_neg_add]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [h2, e_add]; ring
  unfold mean
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun κ _ => ?_
  rw [← mul_sum, box_sum S φ h0]
  unfold term
  rw [Fintype.card_piFinset, prod_div_distrib (fun i => ft (φ i) _), Nat.cast_prod, mul_div_assoc]

theorem ft_zero (g : ZMod q → ℂ) : ft g 0 = ∑ x, g x := by simp [ft, e_zero]

theorem term_zero (S : I → Finset (ZMod q)) (φ : I → ZMod q → ℂ) (h0 : ∀ i x, x ∉ S i → φ i x = 0)
    (g : J → ZMod q → ℂ) (A : J → I → ZMod q) (v : J → ZMod q) :
    term S φ g A v 0 = mean (Fintype.piFinset S) (fun y => ∏ i, φ i (y i))
      * mean univ (fun U : J → ZMod q => ∏ j, g j (U j)) := by
  have h1 := box_sum S φ h0 0
  simp only [Pi.zero_apply, zero_mul, e_zero, mul_one] at h1
  unfold term mean
  have h2 : ∀ i, app (fun i j => A j i) (0 : J → ZMod q) i = 0 := by intro i; simp [app]
  simp only [h2, Pi.zero_apply, neg_zero, zero_mul, sum_const_zero, e_zero, mul_one]
  rw [h1, Fintype.card_piFinset, prod_div_distrib (fun i => ft (φ i) _), Nat.cast_prod, mul_comm]
  congr 1
  rw [← univ_prod_sum, prod_div_distrib, prod_const, card_univ, card_univ, Fintype.card_fun, ZMod.card]
  simp only [ft_zero]
  push_cast; rfl

theorem norm_term (S : I → Finset (ZMod q)) (φ : I → ZMod q → ℂ)
    (g : J → ZMod q → ℂ) (A : J → I → ZMod q) (v κ : J → ZMod q) :
    ‖term S φ g A v κ‖ = (∏ j, ‖ft (g j) (-κ j)‖ / q)
      * ∏ i, ‖ft (φ i) (app (fun i j => A j i) κ i)‖ / (S i).card := by
  unfold term
  rw [norm_mul, norm_mul, norm_e, mul_one, norm_prod, norm_prod]
  simp only [norm_div, Complex.norm_natCast]

end Fourier
open Fourier

theorem fourier_bound : FourierBound := by
  intro q _ I J B C _ _ _ _ a b ha hb S φ hS h0 h1 hφ g m hg1 hg2 A v
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have step : ∀ (β : I → B) (γ : J → C),
      ‖mean (Fintype.piFinset S) (fun y => (∏ i, φ i (β i) (y i)) * ∏ j, g j (γ j) (app A y j - v j))
        - mean (Fintype.piFinset S) (fun y => ∏ i, φ i (β i) (y i))
          * mean univ (fun U : J → ZMod q => ∏ j, g j (γ j) (U j))‖
      ≤ ∑ κ ∈ univ.erase (0 : J → ZMod q), (∏ j, ‖ft (g j (γ j)) (-κ j)‖ / q)
        * ∏ i, ‖ft (φ i (β i)) (app (fun i j => A j i) κ i)‖ / (S i).card := by
    intro β γ
    have hz : ∀ i x, x ∉ S i → φ i (β i) x = 0 := fun i x hx => h0 i _ x hx
    rw [expansion S (fun i => φ i (β i)) hz (fun j => g j (γ j)) A v,
      ← term_zero S (fun i => φ i (β i)) hz (fun j => g j (γ j)) A v,
      ← add_sum_erase _ _ (mem_univ (0 : J → ZMod q)), add_sub_cancel_left]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun κ _ => ?_))
    rw [norm_term]
  refine (sum_le_sum fun β _ => sum_le_sum fun γ _ => step β γ).trans ?_
  have swap : ∀ F : (I → B) → (J → C) → (J → ZMod q) → ℝ,
      ∑ β, ∑ γ, ∑ κ ∈ univ.erase (0 : J → ZMod q), F β γ κ
        = ∑ κ ∈ univ.erase (0 : J → ZMod q), ∑ β, ∑ γ, F β γ κ := by
    intro F
    rw [sum_congr rfl fun β _ => sum_comm, sum_comm]
  rw [swap]
  unfold Delta
  rw [sum_mul]
  refine sum_le_sum fun κ _ => ?_
  set u := app (fun i j => A j i) κ
  simp only [← sum_mul]
  rw [← mul_sum, ← univ_prod_sum (fun j γ => ‖ft (g j γ) (-κ j)‖ / (q : ℝ)),
    ← univ_prod_sum (fun i β => ‖ft (φ i β) (u i)‖ / ((S i).card : ℝ))]
  have hc : ∀ i, (0 : ℝ) < (S i).card := fun i => by exact_mod_cast (hS i).card_pos
  have hA : ∏ j, ∑ γ, ‖ft (g j γ) (-κ j)‖ / (q : ℝ) ≤ W a κ * ∏ j, m j / q := by
    unfold W
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun γ _ => div_nonneg (norm_nonneg _) hq.le) fun j _ => ?_
    rw [← sum_div, ← mul_div_assoc, mul_comm, ← w_neg]
    exact div_le_div_of_nonneg_right (family_le ha (g j) (hg1 j) (hg2 j) _) hq.le
  have hB : ∏ i, ∑ β, ‖ft (φ i β) (u i)‖ / ((S i).card : ℝ) ≤ W b u := by
    unfold W
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun γ _ => div_nonneg (norm_nonneg _) (hc i).le) fun i _ => ?_
    rw [← sum_div, div_le_iff₀ (hc i), mul_comm]
    refine family_le hb (φ i) ?_ (hφ i) _
    rw [sum_comm, ← sum_subset (subset_univ (S i)) (fun x _ hx => by simp [h0 i _ x hx])]
    calc ∑ x ∈ S i, ∑ β, ‖φ i β x‖ ≤ ∑ x ∈ S i, (1 : ℝ) := sum_le_sum fun x _ => h1 i x
      _ = (S i).card := by simp
  have hA0 : 0 ≤ ∏ j, ∑ γ, ‖ft (g j γ) (-κ j)‖ / (q : ℝ) :=
    prod_nonneg fun j _ => sum_nonneg fun γ _ => div_nonneg (norm_nonneg _) hq.le
  have hB0 : 0 ≤ ∏ i, ∑ β, ‖ft (φ i β) (u i)‖ / ((S i).card : ℝ) :=
    prod_nonneg fun i _ => sum_nonneg fun γ _ => div_nonneg (norm_nonneg _) (hc i).le
  calc _ ≤ (W a κ * ∏ j, m j / q) * W b u := mul_le_mul hA hB hB0 (hA0.trans hA)
    _ = _ := by ring

end
end Rejected
