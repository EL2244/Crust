import Block.Joined.Layout.Values
/-! # The number of values that a session may open -/
noncomputable section
namespace Block.Joined.Names
open Finset MoulinUnaided.Box Block.Joined.Layout

theorem card_cand : Fintype.card Cand = 482 := by
  rw [← Fintype.card_congr (proxy_equiv% Cand)]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul]
theorem card_cmp : Fintype.card Cmp = 3580 := by
  rw [← Fintype.card_congr (proxy_equiv% Cmp)]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul, card_cand]
theorem sum_g : ∑ n : NumId, n.g = 76292 := by
  rw [← Equiv.sum_comp (proxy_equiv% NumId)]
  simp only [NumId.proxyTypeEquiv, NumId.g, Fintype.sum_sum_type, Fintype.card_sigma, Equiv.coe_fn_mk, Fintype.card_prod, Fintype.card_fin, Fintype.card_punit, sum_const, card_univ, smul_eq_mul, card_cand]
theorem sum_rows (f : RowId → ℕ) : ∑ r, f r = f .tag + (∑ b, f (.key b) + (∑ g, f (.tie g) + (∑ g, f (.omega g) + (f .bits +
    (∑ x, f (.tz x) + (∑ i, f (.gate i) + (∑ i, f (.cell i) + (∑ i, ∑ g, f (.digit i g) + ∑ i, ∑ g, f (.cover i g))))))))) := by
  rw [← Equiv.sum_comp (proxy_equiv% RowId)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique]
  rfl
theorem sum_size : ∑ r : RowId, r.size = 1100159 := (sum_rows _).trans (by
  simp only [RowId.size, Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, smul_eq_mul])
theorem card_blind : Fintype.card Blind = 566947 := by
  rw [← Fintype.card_congr (proxy_equiv% Blind)]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul, card_cmp, sum_g]; norm_num
theorem card_twin : Fintype.card Factors = 671808 := by
  rw [← Fintype.card_congr (proxy_equiv% Factors)]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul]
theorem card_rows {R : Type} [Fintype R] (s : R → ℕ) {n : ℕ} (h : ∑ r, s r = n) :
    Fintype.card ((r : R) × (_ : Fin (s r)) × Fin 3) = n * 3 ∧ Fintype.card ((r : R) × Fin (s r)) = n := by
  simp only [Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul, ← sum_mul, h, and_self]
theorem card_mask : Fintype.card Mask = 7122207 := by
  rw [← Fintype.card_congr (proxy_equiv% Mask), Fintype.card_sum, Fintype.card_sum, (card_rows RowId.size sum_size).1, (card_rows RowId.size sum_size).2]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul, card_blind, card_twin]
theorem card_lab : Fintype.card Lab = 7134224 := by
  rw [← Fintype.card_congr (proxy_equiv% Lab)]; simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, sum_const, card_univ, smul_eq_mul, card_mask, card_cand]
end Block.Joined.Names
