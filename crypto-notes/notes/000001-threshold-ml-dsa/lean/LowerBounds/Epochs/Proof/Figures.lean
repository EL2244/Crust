import LowerBounds.Epochs.Proof.Tables
import LowerBounds.Epochs.Proof.Split
/-! # The closed form for one fixed set, and the figures -/
noncomputable section
namespace LowerBounds.Epochs
open Finset LowerBounds.Looks
open scoped BigOperators

theorem G_all {T r : ℕ} (hr : r < T) : G T T r = r * (T - 1) / ((T - r) * T ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | r0
  · simp [G]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r0.ne'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hr
  simp only [Nat.succ_eq_add_one] at *
  have one : 1 ∈ Icc 1 (min (s + 1) (s + 1 + d + 1 - (s + 1))) := by simp; omega
  set w : ℕ → Bool → ℕ → ℝ := fun k a _ => if k = 0 then 1 / (s + d + 2) else if k = 1 then
    (if a then 0 else 1 / ((d : ℝ) + 1)) - 1 / (s + d + 2) else 0 with hw
  have key := fun k hk => o_of_folds hr le_rfl (w := w) (fun k _ a c hc _ => by
    obtain rfl : c = 0 := by simpa using hc
    by_cases k0 : k = 0
    · cases a <;> simp [around, enter, hw, k0] <;> field_simp <;> ring
    by_cases k1 : k = 1
    · cases a <;> simp [around, enter, hw, k1] <;> field_simp <;> ring
    · simp [around, enter, hw, k0, k1]) (fun a c hc _ => by
    obtain rfl : c = 0 := by simpa using hc
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), zero_add,
      sum_eq_single_of_mem 1 one fun k hk k1 => by simp at hk; simp [hw, k1]; omega, show s + 1 + d + 1 - (s + 1) + 0 = d + 1 by omega]
    simp [hw]) (k := k) hk
  rw [G, sum_eq_single_of_mem 1 one fun k hk k1 => by
    rw [key k (Icc_subset_Icc_left (Nat.zero_le _) hk)]
    have : k ≠ 0 := by simp at hk; omega
    simp [hw, k1, this], key 1 (Icc_subset_Icc_left (Nat.zero_le _) one), Real.sq_sqrt (mul_nonneg (div_nonneg (by
      simp [dim]; positivity) (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => by positivity))]
  have c1 : ((s + 1 + d).choose s : ℝ) * (d + 1) = (s + 1 + d).choose (s + 1) * (s + 1) := by
    have := Nat.choose_succ_right_eq (s + 1 + d) s
    rw [show s + 1 + d - s = d + 1 by omega] at this
    exact_mod_cast this.symm
  have c0 : (0 : ℝ) < (s + 1 + d).choose (s + 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have c2 : ((s + 1 + d).choose s : ℝ) = (s + 1 + d).choose (s + 1) * (s + 1) / (d + 1) := by rw [← c1]; field_simp
  simp [hw, count, ch_eq, dim, Nat.choose_succ_succ', c2]
  rw [show (s : ℝ) + 1 + d - s = d + 1 by ring]
  field_simp
  ring

theorem numbers_holds : ClaimNumbers := fun N T r hr hN => by
  have h : r < N := hr.trans_le hN
  obtain ⟨a, b⟩ := spectrum_holds N (r + 1) (by omega) h
  rw [orders_eq h] at a b
  refine ⟨fun k hk => space_eq N r k ▸ a k (by simpa using hk), ?_, fun k p hp => oAt_eq_o hp k, o_zero hr hN,
    by simp [many, F_eq hr hN], fun p hp => F_factor hp, G_eq_zero hr hN, G_all hr⟩
  simpa only [space_eq, mem_Icc, Nat.zero_le, true_and] using b

theorem many_le {N T r E : ℕ} {y z : ℝ} (h : √(G N T r) ≤ y) (hz : 0 ≤ z) (e : E * y ^ 2 ≤ z ^ 2) : many N T r E ≤ (1 / T + z) ^ 2 := by
  refine pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.sqrt_le_iff.2 ⟨hz, le_trans ?_ e⟩) _) 2
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.1 h).2) (Nat.cast_nonneg _)

theorem le_many {N T r E : ℕ} {x z : ℝ} (h : x ≤ √(G N T r)) (hx : 0 ≤ x) (hz : 0 ≤ z) (e : z ^ 2 ≤ E * x ^ 2) :
    (1 / T + z) ^ 2 ≤ many N T r E := by
  refine pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.le_sqrt_of_sq_le (e.trans ?_)) _) 2
  exact mul_le_mul_of_nonneg_left ((Real.le_sqrt hx (G_nonneg ..)).1 h) (Nat.cast_nonneg _)

theorem cell {N T r : ℕ} {x y g f : ℝ} (hr : r < T) (hN : T ≤ N) (h : x ≤ √(G N T r) ∧ √(G N T r) ≤ y) (hx : 0 ≤ x)
    (h1 : g - 0.0005 < x ^ 2 ∧ y ^ 2 < g + 0.0005) (h2 : f - 0.0005 < (1 / T + x) ^ 2 ∧ (1 / T + y) ^ 2 < f + 0.0005) :
    |G N T r - g| < 0.0005 ∧ |F N T r - f| < 0.0005 := by
  have a := (Real.le_sqrt hx (G_nonneg ..)).1 h.1
  have b := (Real.sqrt_le_iff.1 h.2).2
  have c := pow_le_pow_left₀ (by positivity) (add_le_add_right h.1 (1 / T)) 2
  have d := pow_le_pow_left₀ (by positivity) (add_le_add_right h.2 (1 / T)) 2
  rw [F_eq hr hN, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem table_holds : ClaimTable := by
  refine ⟨fun T N r g f h => ?_, ?_⟩
  · simp only [columns, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    · exact cell (by decide) (by decide) (t17_16.between ok17_16) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t17_15.between ok17_15) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t17_12.between ok17_12) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t17_8.between ok17_8) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t17_4.between ok17_4) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (x := 0) (y := 0) (by decide) (by decide) (by simp [G]) le_rfl (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t13_12.between ok13_12) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t13_9.between ok13_9) (by norm_num) (by norm_num) (by norm_num)
    · exact cell (by decide) (by decide) (t13_6.between ok13_6) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨a, b⟩ : _ ≤ √(G 25 17 16) ∧ √(G 25 17 16) ≤ _ := t17_16.between ok17_16
    have a2 := le_many (E := 2) (z := 2.019) a (by norm_num) (by norm_num) (by norm_num)
    have b2 := many_le (E := 2) (z := 2.02) b (by norm_num) (by norm_num)
    have a4 := le_many (E := 4) (z := 2.855) a (by norm_num) (by norm_num) (by norm_num)
    have b4 := many_le (E := 4) (z := 2.85579) b (by norm_num) (by norm_num)
    rw [abs_lt, abs_lt]
    norm_num at a2 b2 a4 b4 ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem lasts_of {r L : ℕ} {x y : ℝ} (hr : r < 17) (h : x ≤ √(G 25 17 r) ∧ √(G 25 17 r) ≤ y) (hx : 0 ≤ x)
    (h1 : L * y ^ 2 ≤ 1.5964 ^ 2) (h2 : 1.5965 ^ 2 ≤ (L + 1) * x ^ 2) : many 25 17 r L ≤ 2.74 ∧
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (X : Scheme H (fun _ : Fin E => 25) fun _ => 17) (ρ : ℝ),
      0 < ρ → ρ ≤ X.meanError (fun _ => r) → 𝔼 e, X.size e ≤ 2.74 * ρ ^ 2 → E ≤ L := by
  refine ⟨(many_le h.2 (by norm_num) h1).trans (by norm_num), fun H _ _ E X ρ hρ h3 h4 => not_lt.1 fun lt => ?_⟩
  have a := le_many (E := E) h.1 hx (by norm_num) (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (sq_nonneg x)))
  have b := (mul_le_mul (pow_le_pow_left₀ hρ.le h3 2) a (by positivity) (sq_nonneg _)).trans
    ((equal_holds H E 25 17 r X (by omega) hr (by decide)).trans h4)
  norm_num at b
  nlinarith [pow_pos hρ 2]

theorem count_of {r : ℕ} {x y c δ : ℝ} (h : x ≤ √(G 25 17 r) ∧ √(G 25 17 r) ≤ y) (hx : 0 < x)
    (h1 : (c - δ) * y ^ 2 < 1.5964 ^ 2 ∧ 1.5965 ^ 2 < (c + δ) * x ^ 2 ∧ δ ≤ c ∧ 0 ≤ δ) : |(√2.74 - 1 / 17) ^ 2 / G 25 17 r - c| < δ := by
  have a := (Real.le_sqrt hx.le (G_nonneg ..)).1 h.1
  have b := (Real.sqrt_le_iff.1 h.2).2
  have g : 0 < G 25 17 r := (pow_pos hx 2).trans_le a
  have lo : 1.5964 ≤ √2.74 - 1 / 17 := le_sub_iff_add_le.2 (Real.le_sqrt_of_sq_le (by norm_num))
  have hi : √2.74 - 1 / 17 ≤ 1.5965 := sub_le_iff_le_add.2 (Real.sqrt_le_iff.2 (by norm_num))
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ g, div_lt_iff₀ g]
  constructor
  · nlinarith [pow_le_pow_left₀ (by norm_num) lo 2, mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1.2.2.1), h1.1]
  · nlinarith [pow_le_pow_left₀ (by linarith) hi 2, mul_le_mul_of_nonneg_left a (by linarith [h1.2.2.1, h1.2.2.2] : 0 ≤ c + δ), h1.2.1]

theorem lasts_holds : ClaimLasts := fun r L x δ h => by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · exact ⟨count_of (t17_16.between ok17_16) (by norm_num) (by norm_num),
      lasts_of (by decide) (t17_16.between ok17_16) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨count_of (t17_12.between ok17_12) (by norm_num) (by norm_num),
      lasts_of (by decide) (t17_12.between ok17_12) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨count_of (t17_8.between ok17_8) (by norm_num) (by norm_num),
      lasts_of (by decide) (t17_8.between ok17_8) (by norm_num) (by norm_num) (by norm_num)⟩

end LowerBounds.Epochs
