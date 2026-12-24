import MoulinCores.Proof.Fit

/-! # The verdict as a threshold on the coin -/
noncomputable section
namespace MoulinCores.Threshold
open Common Common.Negacyclic Finset

theorem prime_pos : (0 : ℝ) < prime := by norm_num [prime]

theorem up_off (v : Short) : |(up v : ℝ) - prime * v.val / 2 ^ 17| ≤ 1 / 2 := by
  have h := Nat.div_add_mod (prime * v.val + 2 ^ 16) (2 ^ 17)
  have h' := Nat.mod_lt (prime * v.val + 2 ^ 16) (show 0 < 2 ^ 17 by norm_num)
  rw [up]
  generalize (prime * v.val + 2 ^ 16) / 2 ^ 17 = a at h ⊢
  generalize (prime * v.val + 2 ^ 16) % 2 ^ 17 = b at h h'
  have e : (2 : ℝ) ^ 17 * a + b = prime * v.val + 2 ^ 16 := by exact_mod_cast h
  have e' : (b : ℝ) < 2 ^ 17 := by exact_mod_cast h'
  have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  generalize (prime : ℝ) * v.val = t at e ⊢
  rw [abs_le]
  constructor <;> linarith

theorem down_fract (v : Fp) : (down v : ℝ) + Int.fract ((2 : ℝ) ^ 41 * v.val / prime) = 2 ^ 41 * v.val / prime := by
  have h := Nat.div_add_mod (2 ^ 41 * v.val) prime
  have h' := Nat.mod_lt (2 ^ 41 * v.val) (show 0 < prime by norm_num [prime])
  have hf : ⌊(2 : ℝ) ^ 41 * v.val / prime⌋ = (down v : ℕ) := by
    rw [down]
    generalize 2 ^ 41 * v.val / prime = a at h ⊢
    generalize 2 ^ 41 * v.val % prime = b at h h'
    have e : (prime : ℝ) * a + b = 2 ^ 41 * v.val := by exact_mod_cast h
    have e' : (b : ℝ) < prime := by exact_mod_cast h'
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    rw [Int.floor_eq_iff, le_div_iff₀ prime_pos, div_lt_iff₀ prime_pos]
    generalize (prime : ℝ) = P at e e' ⊢
    push_cast
    constructor <;> linarith
  rw [Int.fract, hf, Int.cast_natCast]
  ring

theorem exists_lift {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = b) : ∃ m : ℤ, a = b + n * m := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a n).1 h.symm
  exact ⟨m, by linarith⟩

theorem gain_eq {k : ℕ} (hk : Scale k) : (gain k : ℝ) * (2 * k * q) = prime - 1 := by
  rcases hk with rfl | rfl | rfl <;> norm_num [gain, prime]

theorem scale_pos {k : ℕ} (hk : Scale k) : (320 : ℝ) ≤ k := by
  rcases hk with rfl | rfl | rfl <;> norm_num

theorem circle_pos {k : ℕ} (hk : Scale k) : 0 < circle k := by
  rcases hk with rfl | rfl | rfl <;> norm_num [circle, stepSize]

theorem circle_le {k : ℕ} (hk : Scale k) : circle k ≤ 0.712 := by
  rcases hk with rfl | rfl | rfl <;> norm_num [circle, stepSize]

theorem ratio_div_circle {k : ℕ} (hk : Scale k) (ν x : Vec 5 ℤ) : logRatio k ν x / circle k =
    -((∑ i, x i * ν i : ℤ) / 2 ^ 17 + (∑ i, ν i ^ 2 : ℤ) / (2 * k * q)) := by
  have := scale_pos hk
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have hq : (q : ℝ) ≠ 0 := by norm_num
  simp only [logRatio, circle, stepSize]
  generalize ((∑ i, x i * ν i : ℤ) : ℝ) = I
  generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S
  field_simp
  ring

theorem passes_iff (κ : Kit) (k : ℕ) (D : Fp) (m : ℤ) : κ.Passes k D ↔ ((κ.coin : ℤ) - (firstCell k D * 2 ^ 35 -
    (∑ U, down (κ.known U) + down κ.hidden : ℕ) - m * 2 ^ 41)) % 2 ^ 41 < 33 * 2 ^ 35 := by
  simp only [Kit.Passes, Kit.cell]
  generalize ∑ U, down (κ.known U) + down κ.hidden = r
  generalize firstCell k D = j
  generalize κ.coin = E
  push_cast
  omega

theorem abs_dot_le {c : Chal} (hc : Fit c) {η : Fin 256 → ℝ} {b : ℝ} (h : ∀ i, |η i| ≤ b) : |∑ i, c i * η i| ≤ 49 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0)
  have h49 : ∑ i, |(c i : ℝ)| ≤ 49 := by exact_mod_cast hc.2.2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => |(c i : ℝ)| * b) fun i _ => ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h49 hb

/-- The second form of `u` is `P u/2^17` up to multiples of `P` and the roundings. -/
theorem product_lift (s₁ : Vec 5 ℤ) (n : Nonce)
    (hn : n.reply = (fun i => (cross n.x s₁ i : Short)) - ∑ U, n.known U - n.hidden) (i : Fin 256) : ∃ m : ℤ,
    ((∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) : ℕ) : ℝ) = prime * cross n.x s₁ i / 2 ^ 17 + prime * m +
      (∑ U, ((up (n.known U i) : ℝ) - prime * (n.known U i).val / 2 ^ 17) + (up (n.reply i) - prime * (n.reply i).val / 2 ^ 17)) +
      (up (n.hidden i) - prime * (n.hidden i).val / 2 ^ 17) := by
  have e : (((∑ U, (n.known U i).val + (n.hidden i).val + (n.reply i).val : ℕ) : ℤ) : Short) = cross n.x s₁ i := by
    have := congrFun hn i
    simp only [Pi.sub_apply, Finset.sum_apply] at this
    rw [Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
    rw [this]; ring
  obtain ⟨m, hm⟩ := exists_lift e
  refine ⟨m, ?_⟩
  have hm' : ∑ U, ((n.known U i).val : ℝ) + (n.hidden i).val + (n.reply i).val = cross n.x s₁ i + 2 ^ 17 * m := by
    exact_mod_cast hm
  rw [sum_sub_distrib, ← sum_div, ← mul_sum]
  generalize (prime : ℝ) = P
  push_cast
  linear_combination (P / 2 ^ 17 : ℝ) * hm'

theorem error_le {k S h f : ℝ} (hk : 320 ≤ k) (hS0 : 0 ≤ S) (hS1 : S ≤ 843 ^ 2) (hh : |h| ≤ 49 * (1 / 2)) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    |-(S / (2 * k * q * prime)) + h / prime + (f - 1 / 2) / 2 ^ 41| ≤ 2.95e-13 := by
  have hP := prime_pos
  have t0 : 0 ≤ S / (2 * k * q * prime) := by positivity
  have t1 : S / (2 * k * q * prime) ≤ 843 ^ 2 / (2 * 320 * q * prime) := by gcongr
  have t2 : |h / prime| ≤ 49 * (1 / 2) / prime := by rw [abs_div, abs_of_pos hP]; gcongr
  generalize S / (2 * k * q * prime) = x at t0 t1 ⊢
  generalize h / prime = y at t2 ⊢
  rw [abs_le] at t2 ⊢
  norm_num [prime] at t1 t2 ⊢
  constructor <;> linarith

/-- There is an integer threshold for the coin, which lies at the level less the log-ratio, up to the known slack and a small error. -/
theorem threshold {k : ℕ} (hk : Scale k) (s₁ : Vec 5 ℤ) {c : Chal} (hc : Fit c) (n : Nonce) (known : Pieces Fp) (hidden : Fp)
    (hν : ∑ i, scale c s₁ i ^ 2 ≤ 843 ^ 2) (hn : n.reply = (fun i => (cross n.x s₁ i : Short)) - ∑ U, n.known U - n.hidden)
    (D : Fp) (hD : D = statistic k s₁ n c + (Kit.mk known hidden 0).mask) : ∃ (y : ℤ) (δ : ℝ),
    (∀ E : ℕ, (Kit.mk known hidden E).Passes k D ↔ ((E : ℤ) - y) % 2 ^ 41 < 33 * 2 ^ 35) ∧ |δ| ≤ 2.95e-13 ∧
    (y : ℝ) / 2 ^ 41 = slack k n.toCover known c D + (level k - logRatio k (scale c s₁) n.x) / circle k + δ := by
  choose m hm using product_lift s₁ n hn
  set a : Fin 256 → ℕ := fun i => ∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) with ha
  have e : ((D.val : ℤ) : Fp) = ((∑ i, c i * a i + gain k * ∑ i, scale c s₁ i ^ 2 + (∑ U, (known U).val + hidden.val : ℕ) : ℤ) : Fp) := by
    rw [square_cross, Int.cast_natCast, ZMod.natCast_zmod_val, hD, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_mul,
      Int.cast_natCast, Int.cast_sum, Nat.cast_add, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val, statistic, Kit.mask, Nonce.product, ha, Int.cast_mul, Int.cast_natCast]
  obtain ⟨m₁, hm₁⟩ := exists_lift e
  have h1 : (D.val : ℝ) = ∑ i, (c i : ℝ) * a i + gain k * (∑ i, scale c s₁ i ^ 2 : ℤ) + (∑ U, ((known U).val : ℝ) + hidden.val) +
      prime * m₁ := by
    have := congrArg (Int.cast : ℤ → ℝ) hm₁
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_sum] at this
    simp only [Int.cast_mul, Int.cast_natCast] at this
    exact this
  have hI : ((∑ i, n.x i * scale c s₁ i : ℤ) : ℝ) = ∑ i, (c i : ℝ) * cross n.x s₁ i := by rw [dot_cross]; push_cast; rfl
  set S : ℝ := ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) with hS
  have hS0 : 0 ≤ S := Int.cast_nonneg (sum_nonneg fun i _ => sq_nonneg _)
  have hS1 : S ≤ 843 ^ 2 := by rw [hS]; exact_mod_cast hν
  set h : ℝ := ∑ i, c i * ((up (n.hidden i) : ℝ) - prime * (n.hidden i).val / 2 ^ 17) with hh
  have hh1 : |h| ≤ 49 * (1 / 2) := abs_dot_le hc fun i => up_off _
  set η : ℝ := ∑ i, c i * (∑ U, ((up (n.known U i) : ℝ) - prime * (n.known U i).val / 2 ^ 17) +
    (up (n.reply i) - prime * (n.reply i).val / 2 ^ 17)) with hη
  have h2 : ∑ i, (c i : ℝ) * a i = prime / 2 ^ 17 * ∑ i, (c i : ℝ) * cross n.x s₁ i + prime * (∑ i, c i * m i : ℤ) + η + h := by
    rw [hη, hh, Int.cast_sum]
    simp only [Int.cast_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hm i]; ring
  set F : ℝ := ∑ U, Int.fract ((2 : ℝ) ^ 41 * (known U).val / prime) with hF
  set f : ℝ := Int.fract ((2 : ℝ) ^ 41 * hidden.val / prime) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have h3 : ((∑ U, down (known U) + down hidden : ℕ) : ℝ) + F + f = 2 ^ 41 * (∑ U, ((known U).val : ℝ) + hidden.val) / prime := by
    have := down_fract hidden
    have h' : ∑ U, (down (known U) : ℝ) + F = ∑ U, 2 ^ 41 * ((known U).val : ℝ) / prime := by
      rw [hF, ← sum_add_distrib]; exact sum_congr rfl fun U _ => down_fract _
    rw [← sum_div, ← mul_sum] at h'
    rw [Nat.cast_add, Nat.cast_sum]
    linear_combination this + h'
  have hk0 := scale_pos hk
  have hg := gain_eq hk
  have hP := prime_pos
  refine ⟨firstCell k D * 2 ^ 35 - (∑ U, down (known U) + down hidden : ℕ) - (∑ i, c i * m i + m₁) * 2 ^ 41,
    -(S / (2 * k * q * prime)) + h / prime + (f - 1 / 2) / 2 ^ 41, fun E => passes_iff ⟨known, hidden, E⟩ k D _, ?_, ?_⟩
  · exact error_le hk0 hS0 hS1 hh1 hf0 hf1
  · rw [sub_div (level k), ratio_div_circle hk, hI, ← hS]
    simp only [slack]
    rw [← hη, ← hF]
    generalize ∑ i, (c i : ℝ) * cross n.x s₁ i = I at h2 ⊢
    generalize ∑ U, ((known U).val : ℝ) + hidden.val = R at h1 h3
    rw [h2] at h1
    have hgain : (gain k : ℝ) / prime = 1 / (2 * k * q) - 1 / (2 * k * q * prime) := by
      have hq : (0 : ℝ) < q := by norm_num
      field_simp
      linear_combination hg
    have h4 : (D.val : ℝ) / prime = I / 2 ^ 17 + (∑ i, c i * m i : ℤ) + η / prime + h / prime + gain k / prime * S + R / prime + m₁ := by
      rw [h1]; field_simp
    rw [h4, hgain]
    generalize ∑ U, down (known U) + down hidden = r at h3 ⊢
    generalize ∑ i, c i * m i = M
    generalize (prime : ℝ) = P at h3 ⊢
    push_cast
    linear_combination (-1 / 2 ^ 41 : ℝ) * h3

/-- The range of the known slack. -/
theorem slack_mem {k : ℕ} (r : Cover) (known : Pieces Fp) {c : Chal} (hc : Fit c) (D : Fp) :
    -1e-6 ≤ slack k r known c D ∧ slack k r known c D ≤ 1 / 64 + 5e-6 := by
  have hP := prime_pos
  have g0 := Int.le_ceil (64 * ((D.val : ℝ) / prime + level k / circle k))
  have g1 := Int.ceil_lt_add_one (64 * ((D.val : ℝ) / prime + level k / circle k))
  have h1 : |∑ i, (c i : ℝ) * (∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
      (up (r.reply i) - prime * (r.reply i).val / 2 ^ 17))| ≤ 49 * (2 ^ 23 * (1 / 2) + 1 / 2) := by
    refine abs_dot_le hc fun i => (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) (up_off _))
    refine (sum_le_card_nsmul _ _ _ fun U _ => up_off _).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have h2 : 0 ≤ ∑ U, Int.fract ((2 : ℝ) ^ 41 * (known U).val / prime) := sum_nonneg fun U _ => Int.fract_nonneg _
  have h3 : ∑ U, Int.fract ((2 : ℝ) ^ 41 * (known U).val / prime) ≤ 2 ^ 23 := by
    refine (sum_le_card_nsmul _ _ 1 fun U _ => (Int.fract_lt_one _).le).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  simp only [slack, firstCell]
  generalize ∑ U, Int.fract ((2 : ℝ) ^ 41 * (known U).val / prime) = F at h2 h3 ⊢
  generalize ∑ i, (c i : ℝ) * (∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
      (up (r.reply i) - prime * (r.reply i).val / 2 ^ 17)) = η at h1 ⊢
  have t2 : |η / prime| ≤ 49 * (2 ^ 23 * (1 / 2) + 1 / 2) / prime := by rw [abs_div, abs_of_pos hP]; gcongr
  generalize η / prime = e at t2 ⊢
  generalize (D.val : ℝ) / prime = d at g0 g1 ⊢
  generalize level k / circle k = l at g0 g1 ⊢
  rw [abs_le] at t2
  norm_num [prime] at t2 h3 ⊢
  constructor <;> linarith

end MoulinCores.Threshold
