import MoulinTracked.Signer.Statement.Number
import MoulinTracked.Signer.Proof.Figures
import Common.Tools.ChallengeLaw
/-! The bound at one bit, the price of a search among the challenges and the term for collisions. -/
noncomputable section
namespace MoulinTracked.Signer.Number
open Common Moulin Finset Real
set_option exponentiation.threshold 6000

theorem collide_le (n d h m N : ℕ) (hd : d ≤ n) (q : n + h + m ≤ N) :
    (Gains.quantum n d h).collide 1 m (1 / 2 ^ 512) ≤ 8 * N ^ 3 / 2 ^ 512 := by
  have hd' : (d : ℝ) ≤ n := by exact_mod_cast hd
  have q' : (n : ℝ) + h + m ≤ N := by exact_mod_cast q
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have i : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
  have one : 1 ≤ √2 := one_le_sqrt.2 one_le_two
  have a : √(2 * ((d : ℝ) + h) * (n + h)) ≤ √2 * (n + h) :=
    sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt zero_le_two]; nlinarith [mul_nonneg (sub_nonneg.2 hd') (add_nonneg n0 h0)]⟩
  have b : 2 * √(2 * ((d : ℝ) + h) * (n + h)) + m ≤ 2 * √2 * N := by
    nlinarith [mul_le_mul_of_nonneg_left q' (zero_le_one.trans one), mul_le_mul_of_nonneg_right one m0]
  have c : (2 * √(2 * ((d : ℝ) + h) * (n + h)) + m) ^ 2 ≤ 8 * N ^ 2 :=
    (pow_le_pow_left₀ (by positivity) b 2).trans_eq (by rw [mul_pow, mul_pow, sq_sqrt zero_le_two]; ring)
  simp only [Gains.quantum, i, Nat.cast_one, one_mul]
  exact (mul_le_mul c (mul_le_mul_of_nonneg_right q' (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

theorem collides : Collides := by
  have i : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
  have low (x y m c : ℝ) (y0 : 0 ≤ y) (m0 : 0 ≤ m) (c0 : 0 ≤ c) (h : y ^ 2 ≤ x) (t : 1 < (2 * y + m) ^ 2 * c) : 1 < (2 * √x + m) ^ 2 * c :=
    t.trans_le (by have := le_sqrt_of_sq_le h; gcongr)
  refine ⟨fun n d h M N => collide_le n d h _ N, fun n M N q => ?_, ?_, ?_, ?_, ?_⟩
  · have q' : (n : ℝ) + (64 * (M + 2) : ℕ) ≤ N := by exact_mod_cast q
    have t0 : (0 : ℝ) ≤ (n : ℝ) + (64 * (M + 2) : ℕ) := by positivity
    simp only [Gains.counted, Nat.cast_one, one_mul]
    generalize (n : ℝ) + (64 * (M + 2) : ℕ) = t at *
    have : t * (t - 1) ≤ N ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this zero_le_two) (by positivity)).trans_eq (by ring)
  · simp only [Gains.quantum, i, Nat.cast_one, one_mul]
    exact low _ (2 ^ 170) _ _ (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num)
  · simp only [Gains.quantum, i, Nat.cast_one, one_mul]
    exact low _ (2 ^ 170) _ _ (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num)
  · simp only [Gains.quantum, i, Nat.cast_one, one_mul]
    exact low _ 0 _ _ le_rfl (by positivity) (by positivity) (by norm_num) (by norm_num)
  · simp only [Gains.counted]
    norm_num

theorem twice {k p Y e w : ℝ} {E : ℕ} (k0 : 0 ≤ k) (hk : k ≤ 1.38) (hp : 0.9958 ≤ p) (p1 : p ≤ 1) (hE : 128 ≤ E) (he : e ≤ 1 / 2 ^ 148)
    (y0 : 0 ≤ Y + e) (w1 : w ≤ 1) (h : w ≤ k * (Y + e) ^ p + 1.05 / 2 ^ E) : w ≤ 2 * max Y (1 / 2 ^ 119) := by
  have a : Y ≤ max Y (1 / 2 ^ 119) := le_max_left _ _
  have b : 1 / 2 ^ 119 ≤ max Y (1 / 2 ^ 119) := le_max_right _ _
  generalize max Y (1 / 2 ^ 119) = δ at *
  rcases le_or_gt (1 / 2) δ with big | small
  · linarith
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) b
  have e1 : e ≤ 0.0001 * δ := he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num)))
  have e2 : (1.05 / 2 ^ E : ℝ) ≤ 0.01 * δ :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two hE)).trans
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num)))
  have z0 : 0 < 1.0001 * δ := by positivity
  have s1 : (Y + e) ^ p ≤ (1.0001 * δ) ^ (0.9958 : ℝ) :=
    (rpow_le_rpow y0 (by linarith) (by linarith)).trans (rpow_le_rpow_of_exponent_ge z0 (by linarith) hp)
  have s2 : (1 / 1.415 : ℝ) ≤ (1.0001 * δ) ^ (0.0042 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) (show (1 / 2 ^ 119 : ℝ) ≤ _ by linarith) (by norm_num))
    have : ((1 / 2 : ℝ) ^ (119 : ℝ)) = 1 / 2 ^ 119 := by rw [show (119 : ℝ) = (119 : ℕ) by norm_num, rpow_natCast, one_div_pow]
    rw [← this, ← rpow_mul (by norm_num)]
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge (z := 119 * 0.0042) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by norm_num)
  have s3 : (1.0001 * δ) ^ (0.9958 : ℝ) ≤ 1.415 * (1.0001 * δ) := by
    rw [show (0.9958 : ℝ) = 1 - 0.0042 by norm_num, rpow_sub z0, rpow_one]
    exact (div_le_div_of_nonneg_left z0.le (by norm_num) s2).trans_eq (by ring)
  have := mul_le_mul hk (s1.trans s3) (rpow_nonneg y0 p) (by norm_num)
  linarith

theorem atMostTwice [Kit] {N E : ℕ} {k p : ℝ} {l : IdealSigner.Caps → Loss} (H : Holds (Within N) l) (F : InNumbers N k p E)
    (k0 : 0 ≤ k) (hk : k ≤ 1.38) (hp : 0.9958 ≤ p) (p1 : p ≤ 1) (hE : 128 ≤ E) : AtMostTwice N := fun C A n d h M r hQ hn hs hd q Y hY => by
  obtain ⟨a, b⟩ := F C A n d h M r hQ hn hs hd q
  obtain ⟨-, -, c⟩ := (H C 4096 r (by norm_num) (by norm_num)).2 A n d h M hn hs
    ((by omega : n + h + M ≤ n + h + 64 * (M + 2)).trans (q.trans (by norm_num)))
  have one : (game C .mu).chance A.shadow ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery C A.shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have μ : (game C .mu).chance A.shadow ≤ 2 * max Y (1 / 2 ^ 119) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · exact twice k0 hk hp p1 hE le_rfl (add_nonneg f0 (by positivity)) one a
    · exact twice k0 hk hp p1 hE (by norm_num) (positive C _) one b
  refine ⟨μ, fun q' => c.trans (add_le_add μ ((collide_le n d h _ _ hd q').trans (by norm_num)))⟩

theorem one_bit : OneBit :=
  ⟨⟨@atMostTwice lines18 _ _ _ _ _ lines18_holds.1 figure.1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @atMostTwice lines18 _ _ _ _ _ lines18_holds.2 figure.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @atMostTwice lines35 _ _ _ _ _ lines35_holds.1 figure.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @atMostTwice lines35 _ _ _ _ _ lines35_holds.2 figure.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem searched : Searched := by
  have : 127 * 2 ^ 225 ≤ 100 * #Ball ∧ 100 * #Ball ≤ 128 * 2 ^ 225 := by
    rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have lo : (127 * 2 ^ 225 : ℝ) ≤ 100 * #Ball := by exact_mod_cast this.1
  have hi : (100 * #Ball : ℝ) ≤ 128 * 2 ^ 225 := by exact_mod_cast this.2
  have p : (0 : ℝ) < #Ball := by linarith
  have μ : (1 : ℝ) / #Ball ≤ 1 / (127 / 100 * 2 ^ 225) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨fun n d h m hm => ?_, ?_⟩
  · have h' : (m : ℝ) + (1 : ℕ) * h ≤ 2 ^ 128 := by exact_mod_cast (by omega : m + 1 * h ≤ 2 ^ 128)
    have a : √(((m : ℝ) + (1 : ℕ) * h) * (1 / #Ball)) ≤ 1 / 2 ^ 48 :=
      sqrt_le_iff.2 ⟨by positivity, (mul_le_mul h' μ (one_div_pos.2 p).le (by positivity)).trans (by norm_num)⟩
    have up (t : ℕ) (y z : ℝ) (dn : d * n ≤ t) (y0 : 0 ≤ y) (hy : (t : ℝ) * (1 / (127 / 100 * 2 ^ 225)) ≤ y ^ 2)
        (hz : (1 / 2 ^ 48 + 2 * y) ^ 2 ≤ z) : (Gains.quantum n d h).search 1 m (1 / #Ball) ≤ z := by
      have dn' : ((1 : ℕ) : ℝ) * d * n ≤ t := by exact_mod_cast (by rw [one_mul]; exact dn : 1 * d * n ≤ t)
      have b : √(((1 : ℕ) : ℝ) * d * n * (1 / #Ball)) ≤ y :=
        sqrt_le_iff.2 ⟨y0, (mul_le_mul dn' μ (one_div_pos.2 p).le t.cast_nonneg).trans hy⟩
      exact (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (mul_nonneg zero_le_two (sqrt_nonneg _)))
        (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans hz
    exact ⟨fun dn => up _ (63 / 100 / 2 ^ 32) _ dn (by positivity) (by norm_num) (by norm_num),
      fun dn => up _ (63 / 100 / 2 ^ 16) _ dn (by positivity) (by norm_num) (by norm_num)⟩
  · have p9 : (0 : ℝ) < 9 * #Ball := mul_pos (by norm_num) p
    have p3 : (0 : ℝ) < 3 * #Ball := mul_pos three_pos p
    simp only [lt_div_iff₀ p9, lt_div_iff₀ p3, div_lt_iff₀ p3]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end MoulinTracked.Signer.Number
