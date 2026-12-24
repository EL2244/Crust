import MoulinTables.Proof.Verdict.Last

/-! # The verdict in three rounds as a threshold on the coin -/
noncomputable section
namespace MoulinTables.Threshold
open Common Common.Negacyclic Finset
open MoulinCores (Chal)
open MoulinCores.Threshold (exists_lift)
variable {m : ℕ}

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

theorem abs_dot_le {c : Chal} (hc : Fit c) {η : Fin 256 → ℝ} {b : ℝ} (h : ∀ i, |η i| ≤ b) : |∑ i, c i * η i| ≤ 49 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0)
  have h49 : ∑ i, |(c i : ℝ)| ≤ 49 := by exact_mod_cast hc.2.2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => |(c i : ℝ)| * b) fun i _ => ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h49 hb

theorem dot_cross {n : ℕ} (c : Chal) (x s : Vec n ℤ) : ∑ i, x i * scale c s i = ∑ k, c k * cross x s k := by
  simpa only [cross, Finset.sum_apply, Int.cast_id] using dot_scale c x s
theorem square_cross {n : ℕ} (c : Chal) (s : Vec n ℤ) : ∑ i, scale c s i ^ 2 = ∑ k, mul c (conj c) k * cross s s k := by
  simpa only [cross, Finset.sum_apply, Int.cast_id] using dot_scale_scale c s
/-- `⟨c, u⟩` on integers. -/
theorem dot_product (c : Chal) (x s : Pair) :
    ∑ k, c k * product x s k = ∑ i, x.1 i * (shift c s).1 i + 2 * ∑ i, x.2 i * (shift c s).2 i := by
  simp only [shift, dot_cross, product, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
  exact sum_congr rfl fun k _ => by ring
/-- `⟨c c*, Γ⟩` on integers. -/
theorem dot_gram (c : Chal) (s : Pair) :
    ∑ k, mul c (conj c) k * gram s k = ∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 := by
  simp only [shift, square_cross, gram, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
  exact sum_congr rfl fun k _ => by ring

theorem ratio_eq (r : Row) (ν x : Pair) : logRatio r ν x = -r.circle * ((∑ i, x.1 i * ν.1 i + 2 * ∑ i, x.2 i * ν.2 i : ℤ) / 2 ^ r.n +
    (∑ i, ν.1 i ^ 2 + 12 * ∑ i, ν.2 i ^ 2 : ℤ) / (2 * r.k₁ * q)) := by
  rw [logRatio, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul]
  generalize ((∑ i, x.1 i * ν.1 i : ℤ) : ℝ) = I
  generalize ((∑ i, x.2 i * ν.2 i : ℤ) : ℝ) = J
  generalize ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) = S
  generalize ((∑ i, ν.2 i ^ 2 : ℤ) : ℝ) = T
  cases r <;> norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂] <;> ring

theorem passes_iff (κ : Kit m) (r : Row) (j M : ℤ) : κ.Passes r j ↔ r.At ((2 ^ 22 / r.cells : ℕ) * j -
    (κ.reply.val + (∑ U, scaled (κ.known U) + scaled κ.hidden) : ℕ) - 2 ^ 22 * M) κ.coin := by
  have e : (κ.reply + κ.coin.1 + scaledSum κ.known κ.hidden).val =
      (κ.reply.val + (∑ U, scaled (κ.known U) + scaled κ.hidden) + κ.coin.1) % 2 ^ 22 := by
    rw [← ZMod.val_natCast, scaledSum]; congr 1; push_cast; rw [ZMod.natCast_zmod_val]; ring
  simp only [Kit.Passes, Kit.cell, Row.At, e]
  generalize κ.reply.val + (∑ U, scaled (κ.known U) + scaled κ.hidden) = R
  cases r <;> simp only [Row.cells, Row.k₀] <;> omega

/-- The second form of `u` is `P u/2^17` up to multiples of `P` and the roundings. -/
theorem second_lift (s : Pair) (n : Nonce m) (hn : n.reply = (fun i => (product n.x s i : Short)) - ∑ U, n.known U - n.hidden)
    (i : Fin 256) : ∃ k : ℤ, ((∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) : ℕ) : ℝ) =
      prime * product n.x s i / 2 ^ 17 + prime * k +
      (∑ U, ((up (n.known U i) : ℝ) - prime * (n.known U i).val / 2 ^ 17) + (up (n.reply i) - prime * (n.reply i).val / 2 ^ 17)) +
      (up (n.hidden i) - prime * (n.hidden i).val / 2 ^ 17) := by
  have e : (((∑ U, (n.known U i).val + (n.hidden i).val + (n.reply i).val : ℕ) : ℤ) : Short) = product n.x s i := by
    have := congrFun hn i
    simp only [Pi.sub_apply, Finset.sum_apply] at this
    rw [Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
    rw [this]; ring
  obtain ⟨k, hk⟩ := exists_lift e
  refine ⟨k, ?_⟩
  have hk' : ∑ U, ((n.known U i).val : ℝ) + (n.hidden i).val + (n.reply i).val = product n.x s i + 2 ^ 17 * k := by
    exact_mod_cast hk
  rw [sum_sub_distrib, ← sum_div, ← mul_sum]
  generalize (prime : ℝ) = P
  push_cast
  linear_combination (P / 2 ^ 17 : ℝ) * hk'

theorem error_le {S h : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 3140 ^ 2) (hh : |h| ≤ 49 * (1 / 2)) :
    |h / prime - S / (2 * 516 * q * prime)| ≤ 4.85e-14 := by
  rw [abs_le] at hh ⊢
  norm_num [prime] at hh hS1 ⊢
  constructor <;> linarith

/-- The threshold lies at the known part less the log-ratio, up to the error of the hidden scaled piece and a small error. -/
theorem threshold (s : Pair) {c : Chal} (hc : Fit c) (n : Nonce m) (φ : Face m) (a : Fp) (hν : ShortShift (shift c s))
    (hn : n.reply = (fun i => (product n.x s i : Short)) - ∑ U, n.known U - n.hidden)
    (D : Fp) (hD : D = statistic s n c + (Kit.mk φ (a, 0) 0).mask) : ∃ (M : ℤ) (δ : ℝ), |δ| ≤ 4.85e-14 ∧ ∀ (υ : Fp) (j : ℤ),
    (((2 ^ 22 / Row.three.cells : ℕ) * j - (φ.reply.val + (∑ U, scaled (φ.known U) + scaled (a, υ)) : ℕ) - 2 ^ 22 * M : ℤ) : ℝ) / 2 ^ 22 =
      (j / 128 - D.val / prime + knownError n.toCover φ c) - logRatio .three (shift c s) n.x / Row.three.circle -
        ((scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime) / 2 ^ 22 + δ := by
  choose k hk using second_lift s n hn
  set t : Fin 256 → ℕ := fun i => ∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) with ht
  have e : ((D.val : ℤ) : Fp) = ((∑ i, c i * t i + Row.three.gain * ∑ i, mul c (conj c) i * gram s i +
      (∑ U, (φ.known U).1.val + a.val + widened φ.reply : ℕ) : ℤ) : Fp) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hD, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_mul,
      Int.cast_natCast, Int.cast_sum, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val, statistic, Kit.mask, Nonce.second, ht, Int.cast_mul, Int.cast_natCast]
  obtain ⟨m₁, hm₁⟩ := exists_lift e
  have h1 : (D.val : ℝ) = ∑ i, (c i : ℝ) * t i + Row.three.gain * (∑ i, mul c (conj c) i * gram s i : ℤ) +
      (∑ U, ((φ.known U).1.val : ℝ) + a.val + widened φ.reply) + prime * m₁ := by
    have := congrArg (Int.cast : ℤ → ℝ) hm₁
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_sum] at this
    simp only [Int.cast_mul, Int.cast_natCast] at this
    exact this
  have hI : ((∑ i, c i * product n.x s i : ℤ) : ℝ) = ∑ i, (c i : ℝ) * product n.x s i := by push_cast; rfl
  have hθ := ratio_eq .three (shift c s) n.x
  rw [← dot_product, hI] at hθ
  rw [dot_gram] at h1
  set S : ℝ := ((∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) : ℝ) with hS
  have hS0 : 0 ≤ S := Int.cast_nonneg (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)))
  have hS1 : S ≤ 3140 ^ 2 := by rw [hS]; exact_mod_cast hν.1
  set h : ℝ := ∑ i, c i * ((up (n.hidden i) : ℝ) - prime * (n.hidden i).val / 2 ^ 17) with hh
  have hh1 : |h| ≤ 49 * (1 / 2) := abs_dot_le hc fun i => up_off _
  set η : ℝ := ∑ i, c i * (∑ U, ((up (n.known U i) : ℝ) - prime * (n.known U i).val / 2 ^ 17) +
    (up (n.reply i) - prime * (n.reply i).val / 2 ^ 17)) with hη
  have h2 : ∑ i, (c i : ℝ) * t i = prime / 2 ^ 17 * ∑ i, (c i : ℝ) * product n.x s i + prime * (∑ i, c i * k i : ℤ) + η + h := by
    rw [hη, hh, Int.cast_sum]
    simp only [Int.cast_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hk i]; ring
  have hP := prime_pos
  have h3 : ((∑ U, scaled (φ.known U) : ℕ) : ℝ) = φ.error + 2 ^ 22 * (∑ U, ((φ.known U).1.val : ℝ)) / prime := by
    rw [Face.error, sum_sub_distrib, ← sum_div, ← mul_sum, Nat.cast_sum]; ring
  refine ⟨∑ i, c i * k i + m₁, h / prime - S / (2 * 516 * q * prime), error_le hS0 hS1 hh1, fun υ j => ?_⟩
  have L0 := Row.three.circle_pos
  have hθ' : logRatio .three (shift c s) n.x / Row.three.circle = -((∑ i, (c i : ℝ) * product n.x s i) / 2 ^ 17 + S / (2 * 516 * q)) := by
    rw [hθ, neg_mul, neg_div, mul_div_cancel_left₀ _ L0.ne']; norm_num [Row.n, Row.k₁, Row.k₂]
  rw [hθ']
  simp only [knownError]
  rw [← hη]
  generalize ∑ i, (c i : ℝ) * product n.x s i = I at h2 ⊢
  generalize ∑ U, ((φ.known U).1.val : ℝ) = R at h1 h3
  rw [h2] at h1
  have hgain : (Row.three.gain : ℝ) / prime = 1 / (2 * 516 * q) - 1 / (2 * 516 * q * prime) := by
    norm_num [Row.gain, Row.k₁, Row.k₂, prime]
  have h4 : (D.val : ℝ) / prime = I / 2 ^ 17 + (∑ i, c i * k i : ℤ) + η / prime + h / prime + Row.three.gain / prime * S + R / prime +
      a.val / prime + widened φ.reply / prime + m₁ := by
    rw [h1]; field_simp; ring
  rw [h4, hgain, show (2 ^ 22 / Row.three.cells : ℕ) = 2 ^ 15 by norm_num [Row.cells]]
  generalize ∑ U, scaled (φ.known U) = ρ at h3 ⊢
  generalize ∑ i, c i * k i = K
  have e5 : (prime : ℝ) * φ.reply.val / 2 ^ 22 / prime = φ.reply.val / 2 ^ 22 := by field_simp
  rw [sub_div (widened φ.reply : ℝ), e5]
  generalize (prime : ℝ) = P at h3 ⊢
  push_cast
  linear_combination (-1 / 2 ^ 22 : ℝ) * h3

end MoulinTables.Threshold
