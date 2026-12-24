import Rejected.Window
open Finset Real
namespace Rejected
namespace Numeric
noncomputable section
open Classical
attribute [local irreducible] q suppIn

theorem window_sum (T : Finset (Fin 256)) (o : ℕ) (g : ℕ → Zq → ℝ) (hg : ∀ t x, 0 ≤ g t x) :
    ∑ c ∈ suppIn T, ∏ t ∈ range T.card, g t (synth c (o + t)) ≤ ∏ t ∈ range T.card, ∑ x, g t x := by
  have h1 : ∑ c ∈ suppIn T, ∏ t ∈ range T.card, g t (synth c (o + t))
      = ∑ u ∈ (suppIn T).image (fun c (t : Fin T.card) => synth c (o + t)), ∏ t : Fin T.card, g t (u t) := by
    rw [sum_image (f := fun u : Fin T.card → Zq => ∏ t : Fin T.card, g t (u t)) (fun c hc c' hc' h =>
      Window.window_inj T o c hc c' hc' (fun t ht => congrFun h ⟨t, ht⟩))]
    apply sum_congr rfl
    intro c _
    rw [Fin.prod_univ_eq_prod_range (fun t => g t (synth c (o + t))) T.card]
  have h2 : ∏ t ∈ range T.card, ∑ x, g t x
      = ∑ u ∈ Fintype.piFinset (fun _ : Fin T.card => (univ : Finset Zq)), ∏ t : Fin T.card, g t (u t) := by
    rw [← prod_univ_sum (fun _ : Fin T.card => (univ : Finset Zq)) (fun t x => g t x),
      Fin.prod_univ_eq_prod_range (fun t => ∑ x, g t x) T.card]
  rw [h1, h2]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u _; exact Fintype.mem_piFinset.2 fun _ => mem_univ _
  · intro u _ _; exact prod_nonneg fun t _ => hg _ _

theorem window_two (T : Finset (Fin 256)) (o m n : ℕ) (h : T.card = m + n) (f g : Zq → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ c ∈ suppIn T, (∏ t ∈ range m, f (synth c (o + t))) * ∏ t ∈ range n, g (synth c (o + (m + t)))
      ≤ (∑ x, f x) ^ m * (∑ x, g x) ^ n := by
  have := window_sum T o (fun t x => if t < m then f x else g x) (fun t x => by split_ifs; exact hf x; exact hg x)
  rw [h, prod_range_add] at this
  have e1 : ∏ t ∈ range m, ∑ x, (if t < m then f x else g x) = (∑ x, f x) ^ m := by
    rw [prod_congr rfl (fun t ht => by simp only [if_pos (mem_range.1 ht)] : ∀ t ∈ range m,
      ∑ x, (if t < m then f x else g x) = ∑ x, f x), prod_const, card_range]
  have e2 : ∏ t ∈ range n, ∑ x, (if m + t < m then f x else g x) = (∑ x, g x) ^ n := by
    rw [prod_congr rfl (fun t ht => by simp only [if_neg (show ¬ m + t < m by omega)] : ∀ t ∈ range n,
      ∑ x, (if m + t < m then f x else g x) = ∑ x, g x), prod_const, card_range]
  rw [e1, e2] at this
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) this
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht)]
  · exact prod_congr rfl fun t ht => by rw [if_neg (show ¬ m + t < m by omega)]

/-- Two windows of r = m + n coefficients that overlap in n: 256 = m + n + m. -/
theorem chord {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) (m n : ℕ) (h : T.card = m + n) (h2 : m + n + m = 256) :
    Ssum a T ≤ (∑ x : Zq, w a x ^ 2) ^ m * (∑ x : Zq, w a x) ^ n := by
  have h0 := w_nonneg (q := q) ha
  have A := window_two T 0 m n h (fun x => w a x ^ 2) (fun x => w a x) (fun x => sq_nonneg _) h0
  have B := window_two T m n m (by omega) (fun x => w a x) (fun x => w a x ^ 2) h0 (fun x => sq_nonneg _)
  rw [mul_comm ((∑ x : Zq, w a x) ^ n)] at B
  have step : ∀ c ∈ suppIn T, ∏ i : Fin 256, w a (synth c i) ≤
      ((∏ t ∈ range m, w a (synth c (0 + t)) ^ 2) * ∏ t ∈ range n, w a (synth c (0 + (m + t)))
       + (∏ t ∈ range n, w a (synth c (m + t))) * ∏ t ∈ range m, w a (synth c (m + (n + t))) ^ 2) / 2 := by
    intro c _
    rw [Fin.prod_univ_eq_prod_range (fun i => w a (synth c i)) 256, ← h2, prod_range_add, prod_range_add,
      prod_pow, prod_pow]
    simp only [Nat.zero_add, Nat.add_assoc]
    have hO : 0 ≤ ∏ t ∈ range n, w a (synth c (m + t)) := prod_nonneg fun t _ => h0 _
    generalize ∏ t ∈ range n, w a (synth c (m + t)) = O at hO ⊢
    generalize ∏ t ∈ range m, w a (synth c t) = X
    generalize ∏ t ∈ range m, w a (synth c (m + (n + t))) = Y
    nlinarith [mul_nonneg hO (sq_nonneg (X - Y))]
  unfold Ssum
  refine le_trans (sum_le_sum step) ?_
  rw [← sum_div, sum_add_distrib]
  linarith

end
end Numeric
end Rejected
