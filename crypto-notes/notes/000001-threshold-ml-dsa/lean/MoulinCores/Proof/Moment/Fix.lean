import MoulinCores.Proof.Moment.Program
import MoulinCores.Proof.Moment.Edge

/-! # The program's arithmetic is sound -/
noncomputable section
namespace MoulinCores.Moment
open Common Finset Real
set_option exponentiation.threshold 1200
set_option maxRecDepth 8000

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
/-- The unit, as a real number. -/
def U : ℝ := 2 ^ 512
theorem U_pos : 0 < U := by unfold U; positivity
theorem one_cast : (one : ℝ) = U := by rw [one, U, Nat.cast_pow, Nat.cast_ofNat]
theorem one_pos' : 0 < one := by unfold one; positivity
theorem le_div_succ (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ (a / d + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (Nat.lt_div_mul_add hd (a := a)).le.trans (by rw [add_mul, one_mul])
theorem le_sub_cast (a b : ℕ) : (a : ℝ) - b ≤ (a - b : ℕ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simpa using h
theorem mul_hi {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : U * x ≤ a) (hb : U * y ≤ b) : U * (x * y) ≤ ((a * b) >>> 512 + 1 : ℕ) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine le_trans ?_ (le_div_succ _ _ (by positivity))
  have := mul_le_mul ha hb (mul_nonneg U_pos.le hy) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]; push_cast
  calc _ = U * x * (U * y) := by unfold U; ring
    _ ≤ _ := this
theorem mul_lo {a b : ℕ} {x y : ℝ} (ha : a ≤ U * x) (hb : b ≤ U * y) : ((a * b) >>> 512 + 0 : ℕ) ≤ U * (x * y) := by
  rw [Nat.shiftRight_eq_div_pow, add_zero]
  refine Nat.cast_div_le.trans ?_
  have := mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)
  rw [div_le_iff₀ (by positivity)]; push_cast
  calc _ ≤ U * x * (U * y) := this
    _ = _ := by unfold U; ring
theorem pow_halve (y : ℝ) (k : ℕ) : y ^ k = (if k % 2 = 1 then y else 1) * (y * y) ^ (k / 2) := by
  conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul, sq]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
theorem power_hi : ∀ (f b k acc : ℕ) (x y : ℝ), 0 ≤ x → 0 ≤ y → k < 2 ^ f → U * x ≤ acc → U * y ≤ b → U * (x * y ^ k) ≤ power 1 f b k acc
  | 0, b, k, acc, x, y, _, _, hk, ha, _ => by obtain rfl : k = 0 := by omega
                                              simpa [power] using ha
  | f + 1, b, k, acc, x, y, hx, hy, hk, ha, hb => by
    simp only [power, force_eq]
    rw [pow_halve, ← mul_assoc x]
    refine power_hi f _ _ _ _ _ (by split_ifs <;> positivity) (by positivity) (by omega) ?_ (mul_hi hy hy hb hb)
    split_ifs
    · exact mul_hi hx hy ha hb
    · simpa using ha
theorem power_lo : ∀ (f b k acc : ℕ) (x y : ℝ), k < 2 ^ f → acc ≤ U * x → b ≤ U * y → power 0 f b k acc ≤ U * (x * y ^ k)
  | 0, b, k, acc, x, y, hk, ha, _ => by obtain rfl : k = 0 := by omega
                                        simpa [power] using ha
  | f + 1, b, k, acc, x, y, hk, ha, hb => by
    simp only [power, force_eq]
    rw [pow_halve, ← mul_assoc x]
    refine power_lo f _ _ _ _ _ (by omega) ?_ (mul_lo hb hb)
    split_ifs
    · exact mul_lo ha hb
    · simpa using ha
theorem raise_hi {b : ℕ} {c : ℝ} (hb : U * exp c ≤ b) (k : ℕ) : U * exp (k * c) ≤ raise 1 b k := by
  simp only [raise, force_eq]
  simpa [exp_nat_mul] using power_hi _ b k one 1 (exp c) zero_le_one (exp_pos _).le Nat.lt_log2_self (by simp [one_cast]) hb
theorem raise_lo {b : ℕ} {c : ℝ} (hb : b ≤ U * exp c) (k : ℕ) : raise 0 b k ≤ U * exp (k * c) := by
  simp only [raise, force_eq]
  simpa [exp_nat_mul] using power_lo _ b k one 1 (exp c) Nat.lt_log2_self (by simp [one_cast]) hb

theorem bases : U * exp (-(1 / 275400000)) ≤ downHi ∧ downLo ≤ U * exp (-(1 / 275400000)) ∧
    U * exp (1 / 275400000) ≤ upHi ∧ upLo ≤ U * exp (1 / 275400000) := by
  have a := abs_le.1 (exp_bound (x := -(1 / 275400000)) (by rw [abs_neg, abs_of_pos] <;> norm_num) (n := 6) (by norm_num))
  have b := abs_le.1 (exp_bound (x := 1 / 275400000) (by rw [abs_of_pos] <;> norm_num) (n := 6) (by norm_num))
  rw [abs_neg] at a
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 275400000)] at a b
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a b
  refine ⟨(mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 a.2) U_pos.le).trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.1 a.1) U_pos.le),
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 b.2) U_pos.le).trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.1 b.1) U_pos.le)⟩ <;> norm_num [U, downHi, downLo, upHi, upLo]

theorem down_hi {k : ℕ} {y : ℝ} (h : (k : ℝ) / 275400000 ≤ y) : U * exp (-y) ≤ raise 1 downHi k :=
  le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) U_pos.le) (raise_hi bases.1 k)
theorem fallHi_ge {k : ℕ} {y : ℝ} (h : (k : ℝ) / 275400000 ≤ y) : U * exp (-y) ≤ fallHi k := by
  simp only [fallHi, force_eq]
  split_ifs with hk
  · exact down_hi h
  · have h1 : ((18874800000 : ℕ) : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
    have h2 : raise 1 downHi 18874800000 ≤ 2 ^ 414 := by decide +kernel
    exact (down_hi (k := 18874800000) (le_trans (by gcongr) h)).trans (by exact_mod_cast h2)
theorem fallLo_le {k : ℕ} {y : ℝ} (h : y ≤ (k : ℝ) / 275400000) : fallLo k ≤ U * exp (-y) := by
  simp only [fallLo, force_eq]
  split_ifs with hk
  · exact (raise_lo bases.2.1 k).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) U_pos.le)
  · have := U_pos; push_cast; positivity

/-! ## The weights of the table -/
def doubled (x : ℕ) : ℕ := if x = 0 then 2 * Table.mag 0 else Table.mag x
theorem wt_checks : ∀ x < 29, wtLo x * 2 ^ 450 ≤ doubled x * raise 0 upLo (15300000 * (x * x)) ∧
    doubled x * raise 1 upHi (15300000 * (x * x)) ≤ wtHi x * 2 ^ 450 ∧ (x ≠ 0 → wtHi x ≤ wtLo 0) := by decide +kernel
theorem wt_mem {x : ℤ} {d : ℕ} (hd : x.natAbs = d) (h : d ≤ 28) : wtLo d ≤ 2 ^ 128 * wt x ∧ 2 ^ 128 * wt x ≤ wtHi d := by
  obtain ⟨c1, c2, -⟩ := wt_checks d (by omega)
  have c1 : (wtLo d : ℝ) * 2 ^ 450 ≤ doubled d * raise 0 upLo (15300000 * (d * d)) := by exact_mod_cast c1
  have c2 : (doubled d : ℝ) * raise 1 upHi (15300000 * (d * d)) ≤ wtHi d * 2 ^ 450 := by exact_mod_cast c2
  have e : ((15300000 * (d * d) : ℕ) : ℝ) * (1 / 275400000) = x ^ 2 / 18 := by
    have : (d : ℝ) * d = x ^ 2 := by rw [← hd, ← sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast; rw [this]; ring
  have r1 := raise_lo bases.2.2.2 (15300000 * (d * d))
  have r2 := raise_hi bases.2.2.1 (15300000 * (d * d))
  rw [e] at r1 r2
  have m : 2 ^ 128 * wt x * 2 ^ 450 = doubled d * (U * exp (x ^ 2 / 18)) := by
    unfold wt mass doubled U
    rw [hd]
    by_cases h0 : x = 0
    · obtain rfl : d = 0 := by omega
      rw [if_pos h0, if_pos rfl]; push_cast; ring
    · rw [if_neg h0, if_neg (by omega)]; ring
  have d0 : (0 : ℝ) ≤ doubled d := Nat.cast_nonneg _
  constructor <;> refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 450) <;> rw [m]
  · exact c1.trans (mul_le_mul_of_nonneg_left r1 d0)
  · exact (mul_le_mul_of_nonneg_left r2 d0).trans c2
theorem wt_le_top (x : ℤ) : wt x ≤ wt 0 := by
  by_cases h : x.natAbs ≤ 28
  · by_cases h0 : x = 0
    · rw [h0]
    · have c : (wtHi x.natAbs : ℝ) ≤ wtLo 0 := by exact_mod_cast (wt_checks _ (by omega)).2.2 (by omega)
      have := (wt_mem rfl h).2.trans (c.trans (wt_mem (x := 0) rfl (by norm_num)).1)
      exact le_of_mul_le_mul_left this (by positivity)
  · rw [wt_of_lt (by rw [← Int.natCast_natAbs]; omega)]; exact wt_nonneg 0
theorem gap_le (i : ℕ) : 2 ^ 128 * (wt 0 - wt ((i : ℤ) - 60)) ≤ gapHi i := by
  have d : ((i : ℤ) - 60).natAbs = dist i 60 := by unfold dist; omega
  have t := (wt_mem (x := 0) (d := 0) rfl (by norm_num)).2
  unfold gapHi
  split_ifs with h
  · refine le_trans ?_ (le_sub_cast _ _)
    rw [mul_sub]; linarith [(wt_mem d h).1]
  · have := wt_nonneg ((i : ℤ) - 60); rw [mul_sub]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 128) this]

/-! ## Sums -/
theorem total_eq (f : ℕ → ℕ) : ∀ n acc, total f n acc = acc + ∑ i ∈ range n, f i
  | 0, _ => rfl
  | n + 1, acc => by rw [total, force_eq, total_eq f n, sum_range_succ]; omega
theorem sum_Icc_up (n : ℕ) (f : ℤ → ℝ) : ∑ x ∈ Icc (-n : ℤ) n, f x = ∑ i ∈ range (2 * n + 1), f (i - n) := by
  refine sum_bij' (fun x _ => (x + n).toNat) (fun i _ => (i : ℤ) - n) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_Icc, mem_range] <;> intros
  any_goals omega
  congr 1; omega
theorem sum_Icc_down (n : ℕ) (f : ℤ → ℝ) : ∑ x ∈ Icc (-n : ℤ) n, f x = ∑ i ∈ range (2 * n + 1), f (n - i) := by
  refine sum_bij' (fun x _ => (n - x).toNat) (fun i _ => (n : ℤ) - i) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_Icc, mem_range] <;> intros
  any_goals omega
  congr 1; omega
theorem total_ge {f : ℕ → ℕ} {g : ℕ → ℝ} {n : ℕ} {c : ℝ} (h : ∀ i < n, c * g i ≤ f i) : c * ∑ i ∈ range n, g i ≤ total f n 0 := by
  rw [total_eq, zero_add, mul_sum]; push_cast; exact sum_le_sum fun i hi => h i (mem_range.1 hi)
theorem total_le {f : ℕ → ℕ} {g : ℕ → ℝ} {n : ℕ} {c : ℝ} (h : ∀ i < n, f i ≤ c * g i) : total f n 0 ≤ c * ∑ i ∈ range n, g i := by
  rw [total_eq, zero_add, mul_sum]; push_cast; exact sum_le_sum fun i hi => h i (mem_range.1 hi)
theorem times_ge {a d : ℕ} {x y : ℝ} (hx : x ≤ a) (hx0 : 0 ≤ x) (hy : ((d : ℝ) / 100) ^ 2 ≤ y ^ 2) : U * (x * bell y) ≤ times a d := by
  simp only [times, force_eq]
  split_ifs with h
  · obtain rfl : x = 0 := le_antisymm (by simpa [h] using hx) hx0
    simp
  · have := fallHi_ge (k := 9630 * (d * d)) (y := 107 / 306 * y ^ 2) (by push_cast; nlinarith)
    push_cast
    calc _ = x * (U * bell y) := by ring
      _ ≤ _ := mul_le_mul hx this (mul_pos U_pos (bell_pos _)).le (Nat.cast_nonneg _)

/-! ## Prices -/
theorem excess_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : excess s ≤ excess t := by
  have e : exp t = exp s * exp (t - s) := by rw [← exp_add]; congr 1; ring
  have := add_one_le_exp (t - s); have := one_le_exp hs
  unfold excess; nlinarith [exp_pos s]
theorem excess_small {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : excess t ≤ t ^ 2 / 2 * (1 + t) := by
  have := exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
  norm_num at this
  unfold excess; nlinarith [pow_nonneg h0 3]
theorem add_slack {a : ℕ} {x : ℝ} (h : U * x ≤ a) : U * (x + 1 / 2 ^ 100) ≤ (a + 2 ^ 412 : ℕ) := by
  push_cast; have : U * (1 / 2 ^ 100) = 2 ^ 412 := by unfold U; norm_num
  linarith
theorem excess_large {y : ℝ} (hx : 0 ≤ y) (τ : ℕ) (t2 : 9.81 * y ≤ τ * (1 / 275400000)) :
    U * (excess (9.81 * y) / 9.81 ^ 2) ≤ ((raise 1 upHi τ - one - τ * one / 275400000) * 10000 / 962361 + 1 : ℕ) := by
    have u := U_pos
    have e := excess_mono (by positivity) t2
    have r := raise_hi bases.2.2.1 τ
    have d : ((τ * one / 275400000 : ℕ) : ℝ) ≤ U * (τ * (1 / 275400000)) := Nat.cast_div_le.trans (by push_cast; rw [one_cast]; exact le_of_eq (by ring))
    have s1 := le_sub_cast (raise 1 upHi τ) one
    have s2 := le_sub_cast (raise 1 upHi τ - one) (τ * one / 275400000)
    rw [one_cast] at s1
    refine le_trans ?_ (le_div_succ _ _ (by norm_num))
    rw [Nat.cast_mul]
    generalize ((raise 1 upHi τ - one - τ * one / 275400000 : ℕ) : ℝ) = z at s2
    have : U * excess (9.81 * y) ≤ z := (mul_le_mul_of_nonneg_left e u.le).trans (by unfold excess; linarith)
    push_cast
    rw [show U * (excess (9.81 * y) / 9.81 ^ 2) = U * excess (9.81 * y) * 10000 / 962361 by norm_num; ring]
    gcongr
theorem excessHi_ge {a : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : U * x ≤ a) : U * (excess (9.81 * (x + 1 / 2 ^ 100)) / 9.81 ^ 2) ≤ excessHi a := by
  have h := add_slack h
  have hx : 0 ≤ x + 1 / 2 ^ 100 := by positivity
  simp only [excessHi, force_eq]
  generalize x + 1 / 2 ^ 100 = y at h hx
  generalize a + 2 ^ 412 = b at h
  have u := U_pos
  split_ifs with hb
  · have hb : (b : ℝ) ≤ U / 2 ^ 14 := by
      have : (b : ℝ) ≤ 2 ^ 498 := by exact_mod_cast hb
      refine this.trans (by unfold U; norm_num)
    have y1 : y ≤ 1 / 2 ^ 14 := le_of_mul_le_mul_left (h.trans (hb.trans_eq (by ring))) u
    have e := excess_small (t := 9.81 * y) (by positivity) (by linarith)
    refine le_trans ?_ (le_div_succ _ _ (by unfold one; positivity))
    push_cast; rw [one_cast, le_div_iff₀ (by positivity)]
    have s : (U * y) * (U * y) ≤ b * b := mul_le_mul h h (by positivity) (Nat.cast_nonneg _)
    have e2 : excess (9.81 * y) / 9.81 ^ 2 ≤ y ^ 2 / 2 * 1.001 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg y]
    calc _ ≤ U * (y ^ 2 / 2 * 1.001) * (2000 * U) := by gcongr
      _ = (U * y) * (U * y) * 1001 := by ring
      _ ≤ _ := by gcongr
  · refine excess_large hx _ ?_
    have t := le_div_succ (b * 2701674000) one one_pos'
    rw [Nat.cast_mul, one_cast, div_le_iff₀ u] at t
    refine le_of_mul_le_mul_left ?_ u
    generalize ((b * 2701674000 / one + 1 : ℕ) : ℝ) = τ at t
    push_cast at t; nlinarith
theorem priceHi_ge {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : U * x ≤ a) (hb : U * y ≤ b) : U * price x y ≤ priceHi a b := by
  have u := U_pos
  rw [price, priceHi, mul_max_of_nonneg _ _ u.le, Nat.cast_max]
  refine max_le_max (excessHi_ge hx ha) (le_trans ?_ (le_div_succ _ _ (by unfold one; positivity)))
  have h := add_slack hb
  have s := mul_le_mul h h (by positivity) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_mul, one_cast, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) s; push_cast; ring
theorem price_nonneg (x y : ℝ) : 0 ≤ price x y := le_max_of_le_right (by positivity)

end MoulinCores.Moment
