import AllLive.Proof.Facts.RateSum
/-! # The share of challenges that pass the filter, by Cantelli's inequality -/
noncomputable section
namespace AllLive.Proof
namespace Rate
open Classical Common Function
open Finset hiding image
/-- The pairs of places at one difference. -/
def Y (x : Pl) (c : Ch) : ℤ := ∑ a, c a ^ 2 * c (a + x) ^ 2
theorem Y_neg (x : Pl) (c : Ch) : Y (-x) c = Y x c := by
  rw [Y, ← Equiv.sum_comp (Equiv.addRight x)]
  exact sum_congr rfl fun a _ => by simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring
theorem sum_split (f : Pl → ℤ) : ∑ x, f x = f 0 + f 128 + ∑ d ∈ lags, f d + ∑ d ∈ lags, f (-d) := by
  have e : (univ : Finset Pl) = insert 0 (insert 128 (lags ∪ lags.map (Equiv.neg Pl).toEmbedding)) := by unfold lags; decide +kernel
  rw [e, sum_insert (by unfold lags; decide +kernel), sum_insert (by unfold lags; decide +kernel),
    sum_union (by unfold lags; decide +kernel), sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.neg_apply]; ring
theorem two_D {c : Ch} (hc : c ∈ Sphere) : 2 * D c = 2352 - Y 128 c := by
  have e : ∑ x, Y x c = 49 * 49 := by
    simp only [Y]
    rw [sum_comm, ← sum_sq hc, sum_mul_sum]
    exact sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft a) fun b => c a ^ 2 * c b ^ 2
  have e0 : Y 0 c = 49 := by simp only [Y, add_zero, sq_sq hc, sum_sq hc]
  rw [sum_split] at e
  simp only [Y_neg] at e
  have : D c = ∑ d ∈ lags, Y d c := rfl
  omega
theorem half_ne (a : Pl) : a ≠ a + 128 := ne_of_val (by have := add_cases a 128; have : (128 : Pl).val = 128 := rfl; omega)
theorem S_Y : S (Y 128) = 256 * n2 := by
  unfold Y; simp only [S_sum, S_two (half_ne _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
theorem S_Y_sq : S (fun c => Y 128 c * Y 128 c) = 256 * (2 * n2 + 254 * n4) := by
  have h8 : (128 : Pl).val = 128 := rfl
  have t (a x : Pl) : S (fun c => c a ^ 2 * c (a + 128) ^ 2 * (c (a + x) ^ 2 * c (a + x + 128) ^ 2)) =
      (if x = 0 then n2 - n4 else 0) + (if x = 128 then n2 - n4 else 0) + n4 := by
    by_cases x0 : x = 0
    · subst x0
      rw [if_pos rfl, if_neg (by decide), add_zero a, S_congr (g := fun c => c a ^ 2 * c (a + 128) ^ 2) fun c hc => by
        linear_combination (c (a + 128) ^ 2 * c (a + 128) ^ 2) * sq_sq hc a + c a ^ 2 * sq_sq hc (a + 128), S_two (half_ne a)]; ring
    by_cases x8 : x = 128
    · subst x8
      rw [if_neg x0, if_pos rfl, add_assoc a, show (128 + 128 : Pl) = 0 by decide, add_zero a,
        S_congr (g := fun c => c a ^ 2 * c (a + 128) ^ 2) fun c hc => by
          linear_combination (c (a + 128) ^ 2 * c (a + 128) ^ 2) * sq_sq hc a + c a ^ 2 * sq_sq hc (a + 128), S_two (half_ne a)]; ring
    have h0 : x.val ≠ 0 := fun e => x0 (Fin.ext e)
    have h1 : x.val ≠ 128 := fun e => x8 (Fin.ext e)
    have := a.2; have := x.2
    have e1 := add_cases a 128; have e2 := add_cases a x; have e3 := add_cases (a + x) 128
    simp only [← mul_assoc]
    rw [if_neg x0, if_neg x8, S_four (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega))
      (ne_of_val (by omega)) (ne_of_val (by omega))]; ring
  have e (c : Ch) : Y 128 c * Y 128 c = ∑ a, ∑ x, c a ^ 2 * c (a + 128) ^ 2 * (c (a + x) ^ 2 * c (a + x + 128) ^ 2) := by
    rw [Y, sum_mul_sum]
    exact sum_congr rfl fun a _ => (Equiv.sum_comp (Equiv.addLeft a) fun b => c a ^ 2 * c (a + 128) ^ 2 * (c b ^ 2 * c (b + 128) ^ 2)).symm
  simp only [e, S_sum, t, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
theorem S_G : 2 * S G = 2352 * #Sphere - 256 * n2 := by
  have := S_G_even (w := fun _ => 1) fun _ _ => rfl
  simp only [one_mul] at this
  rw [this, ← S_mul, S_congr fun c hc => two_D hc, S_sub, S_const, S_Y]; ring
theorem S_D_sq : 4 * S (fun c => D c * D c) = 2352 ^ 2 * #Sphere - 2 * 2352 * (256 * n2) + 256 * (2 * n2 + 254 * n4) := by
  rw [← S_mul, S_congr (g := fun c => 2352 ^ 2 - 2 * 2352 * Y 128 c + Y 128 c * Y 128 c) fun c hc => by
    have := two_D hc; linear_combination (2 * D c + 2352 - Y 128 c) * this, S_add, S_sub, S_const, S_mul, S_Y, S_Y_sq]; ring
theorem filter_iff (c : Ch) : Filter c ↔ G c ≤ 1250 := by simp only [Filter, G, lags, times_conj]
/-- Cantelli's inequality, around the point 663. -/
theorem refused : 588 ^ 2 * (#{c ∈ Sphere | ¬ Filter c} : ℤ) ≤ S fun c => (G c - 663) ^ 2 := by
  rw [card_filter]; push_cast; rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases h : Filter c
  · rw [if_neg (not_not.2 h), mul_zero]; exact sq_nonneg _
  · rw [if_pos h]; rw [filter_iff] at h; nlinarith
theorem count : 135499 * (#Sphere : ℤ) ≤ 1000000 * #{c ∈ Sphere | Filter c} := by
  have e : S (fun c => (G c - 663) ^ 2) = S (fun c => G c * G c) - 1326 * S G + #Sphere * 663 ^ 2 := by
    rw [← S_mul, ← S_const, ← S_sub, ← S_add]; exact S_congr fun c _ => by ring
  have t : (#{c ∈ Sphere | Filter c} : ℤ) + #{c ∈ Sphere | ¬ Filter c} = #Sphere := by
    exact_mod_cast card_filter_add_card_filter_not (s := Sphere) Filter
  have := refused; have := S_G_sq; have := S_G; have := S_D_sq; have := n2_eq; have := n3_eq; have := n4_eq
  have : (0 : ℤ) ≤ #Sphere := by positivity
  linarith
theorem share (B : Finset Ch) (e : Sphere = B) : 0.135499 * (#B : ℝ) ≤ #{c ∈ B | Filter c} := by
  subst e
  have : (135499 : ℝ) * #Sphere ≤ 1000000 * #{c ∈ Sphere | Filter c} := by exact_mod_cast count
  linarith
end Rate
theorem filterRate : FilterRate := Rate.share _ Rate.sphere_eq
end AllLive.Proof
