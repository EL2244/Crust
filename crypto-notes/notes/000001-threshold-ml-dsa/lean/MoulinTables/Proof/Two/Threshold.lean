import MoulinTables.Proof.Two.Digit
import MoulinTables.Proof.Shifts

/-! # The verdict in two rounds as a threshold on the coin -/
noncomputable section
namespace MoulinTables.Two
open Common Common.Negacyclic Finset
open MoulinCores (Chal)
open MoulinCores.Threshold (exists_lift)
variable {r : Row} {m : ℕ}

/-- The scaled form of a value `u` modulo `a` is `b u/a`, up to multiples of `b` and the errors. -/
theorem pieces_lift {a : ℕ} [NeZero a] (b : ℕ) (x υ : Fin m → ZMod a) (h e : ZMod a) {u : ℤ} (he : e = u - ∑ U, x U - h) :
    ∃ k : ℤ, ∀ z : ZMod a, ((∑ U, scaled b (x U, υ U) + near b e + scaled b (h, z) : ℕ) : ℝ) =
      b * u / a + b * k + (∑ U, slip b (x U, υ U) + off b e) + slip b (h, z) := by
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
  obtain ⟨k, hk⟩ := exists_lift (n := a) (a := (∑ U, (x U).val + h.val + e.val : ℕ)) (b := u) (by
    rw [Int.cast_natCast]; simp only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]; rw [he]; ring)
  have hk' : ∑ U, ((x U).val : ℝ) + h.val + e.val = u + a * k := by exact_mod_cast hk
  refine ⟨k, fun z => ?_⟩
  simp only [slip, off]
  rw [sum_sub_distrib, ← sum_div, ← mul_sum]
  push_cast
  field_simp
  linear_combination (b : ℝ) * hk'

theorem weigh_cast {S : Type} [CommRing S] (c : Chal) (u : Fin 256 → ℤ) (g : Fin 128 → ℤ) :
    ((weigh c u g : ℤ) : S) = weigh c (fun i => (u i : S)) fun i => (g i : S) := by simp [weigh]
theorem sum_ratio {n : ℕ} (w u : Fin n → ℤ) (M N : ℝ) : ∑ i, w i * (M * u i / N) = M * ((∑ i, w i * u i : ℤ) / N) := by
  rw [Int.cast_sum, sum_div, mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
theorem weigh_mul (c : Chal) (u : Fin 256 → ℝ) (g : Fin 128 → ℝ) (M : ℝ) : weigh c (fun i => M * u i) (fun i => M * g i) = M * weigh c u g := by
  simp only [weigh, mul_add, mul_sum, mul_left_comm M]
theorem weigh_add {R : Type} [CommRing R] (c : Chal) (u u' : Fin 256 → R) (g g' : Fin 128 → R) :
    weigh c (fun i => u i + u' i) (fun i => g i + g' i) = weigh c u g + weigh c u' g' := by
  simp only [weigh, mul_add, sum_add_distrib]; ring
theorem weigh_sum {R : Type} [CommRing R] (c : Chal) (u : Fin m → Fin 256 → R) (g : Fin m → Fin 128 → R) :
    weigh c (fun i => ∑ U, u U i) (fun i => ∑ U, g U i) = ∑ U, weigh c (u U) (g U) := by
  simp only [weigh, mul_sum, sum_add_distrib]; rw [sum_comm, sum_comm (s := (univ : Finset (Fin 128)))]
/-- The weights read half of `Γ`. -/
theorem weight_gram (c : Chal) (s : Pair) : ∑ i : Fin 128, weight c i * gram s (i.castLE (by norm_num)) = ∑ k, mul c (conj c) k * gram s k := by
  rw [dot_self_conj (conj_mul_conj c) (conj_gram s), ← add_sum_erase _ _ (mem_univ (0 : Fin 128)), mul_sum]
  congr 1
  · simp [weight]
  · refine sum_bij (fun i _ => i.castLE (by norm_num)) (fun i hi => ?_) (fun i _ j _ e => Fin.castLE_injective _ e) (fun k hk => ?_) fun i hi => ?_
    · have := Fin.pos_iff_ne_zero.2 (ne_of_mem_erase hi); have := i.2
      simp only [mem_filter, mem_univ, true_and, Fin.val_castLE]; exact ⟨by assumption, by omega⟩
    · simp only [mem_filter, mem_univ, true_and] at hk
      exact ⟨⟨k.val, by omega⟩, mem_erase.2 ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, mem_univ _⟩, rfl⟩
    · rw [weight, if_neg (ne_of_mem_erase hi), mul_assoc]

/-- The sum that the cell reads beside the coin. -/
def Attempt.base (t : Attempt r m) : ℕ :=
  t.reply.2.2.val + (∑ U, scaled (2 ^ 22) ((t.known U).2.2, (t.spread U).2.2) + scaled (2 ^ 22) (t.hidden.2.2, t.dither.2.2))
theorem passes_iff (t : Attempt r m) (j M : ℤ) : t.Passes j ↔ r.At ((2 ^ 22 / r.cells : ℕ) * j - t.base - 2 ^ 22 * M) t.coin := by
  have e : (t.reply.2.2 + t.coin.1 + (∑ U, (t.known U).turn (t.spread U) + t.hidden.turn t.dither)).val = (t.base + t.coin.1) % 2 ^ 22 := by
    rw [← ZMod.val_natCast, Attempt.base]; congr 1; simp only [Piece.turn]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  simp only [Attempt.Passes, Attempt.cell, Row.At, e]
  generalize t.base = R
  cases r <;> simp only [Row.cells, Row.k₀] <;> omega

/-- The hidden piece of `r̂` that gives the value `v`. It reads the first two parts of `υ` alone. -/
def Attempt.rest (t : Attempt r m) (c : Chal) (v : Fm m) (x : Fin 256 → Ring r) (y : Fin 128 → Fp) : Fm m :=
  v - t.part c - t.hidden.share (x, y, 0) c
/-- The errors of the hidden scaled pieces. -/
def Attempt.hiddenError (t : Attempt r m) (c : Chal) (v : Fm m) (υ : Piece r m) : ℝ :=
  slip (2 ^ 22) (t.rest c v υ.1 υ.2.1, υ.2.2) / 2 ^ 22 -
    weigh c (fun i => slip (modulus m) (t.hidden.1 i, υ.1 i)) (fun i => slip (modulus m) (t.hidden.2.1 i, υ.2.1 i)) / modulus m

theorem at_base (t : Attempt r m) (c : Chal) (v : Fm m) (υ : Piece r m) (E : ℕ × ℕ) : (t.at c v υ E).base = t.reply.2.2.val +
    (∑ U, scaled (2 ^ 22) ((t.known U).2.2, (t.spread U).2.2) + scaled (2 ^ 22) (t.rest c v υ.1 υ.2.1, υ.2.2)) := by
  simp only [Attempt.base, Attempt.at, Attempt.rest, Piece.share]

theorem gain_eq (r : Row) : (r.gain : ℝ) / prime = 1 / (2 * r.k₁ * q) - 1 / (2 * r.k₁ * q * prime) := by
  cases r <;> norm_num [Row.gain, Row.k₁, Row.k₂, prime]

/-- The threshold lies at the known part less the log-ratio, up to the errors of the hidden pieces and a small error. -/
theorem threshold (s : Pair) (c : Chal) (t : Attempt r m) (ht : t.True s) (v : Fm m) (υ : Piece r m) (E : ℕ × ℕ) : ∃ M : ℤ, ∀ j : ℤ,
    (((2 ^ 22 / r.cells : ℕ) * j - (t.at c v υ E).base - 2 ^ 22 * M : ℤ) : ℝ) / 2 ^ 22 =
      (j / r.cells - v.val / modulus m + t.error c) - logRatio r (shift c s) t.x / r.circle - t.hiddenError c v υ -
        (∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) / (2 * r.k₁ * q * prime) := by
  have M0 : (0 : ℝ) < modulus m := lt_of_lt_of_le (by norm_num) (modulus_ge m)
  choose k hk using fun i => pieces_lift (modulus m) (fun U => (t.known U).1 i) (fun U => (t.spread U).1 i) (t.hidden.1 i) (t.reply.1 i)
    (u := product t.x s i) (by rw [ht.1]; simp)
  choose l hl using fun i => pieces_lift (modulus m) (fun U => (t.known U).2.1 i) (fun U => (t.spread U).2.1 i) (t.hidden.2.1 i) (t.reply.2.1 i)
    (u := r.gain * gram s (i.castLE (by norm_num))) (by rw [ht.2]; simp)
  set a := t.rest c v υ.1 υ.2.1 with ha
  set f : Fin 256 → ℕ := fun i => ∑ U, scaled (modulus m) ((t.known U).1 i, (t.spread U).1 i) + near (modulus m) (t.reply.1 i) +
    scaled (modulus m) (t.hidden.1 i, υ.1 i) with hf
  set g : Fin 128 → ℕ := fun i => ∑ U, scaled (modulus m) ((t.known U).2.1 i, (t.spread U).2.1 i) + near (modulus m) (t.reply.2.1 i) +
    scaled (modulus m) (t.hidden.2.1 i, υ.2.1 i) with hg
  obtain ⟨n, hn⟩ := exists_lift (n := modulus m) (a := v.val) (b := weigh c (fun i => (f i : ℤ)) (fun i => (g i : ℤ)) +
      (∑ U, (t.known U).2.2.val + a.val + near (modulus m) t.reply.2.2 : ℕ)) (by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast, weigh_cast]
    simp only [Int.cast_natCast]
    simp only [hf, hg, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val, weigh_add, weigh_sum, ha, Attempt.rest,
      Cover.part, Piece.share, sum_add_distrib]
    ring)
  have h1 : (v.val : ℝ) = weigh c (fun i => (f i : ℝ)) (fun i => (g i : ℝ)) +
      (∑ U, ((t.known U).2.2.val : ℝ) + a.val + near (modulus m) t.reply.2.2) + modulus m * n := by
    have := congrArg (Int.cast : ℤ → ℝ) hn
    rw [Int.cast_add, Int.cast_add, weigh_cast] at this
    simpa using this
  have hθ := Threshold.ratio_eq r (shift c s) t.x
  rw [← Threshold.dot_product] at hθ
  have hS := (weight_gram c s).trans (Threshold.dot_gram c s)
  generalize (∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) = S at hθ hS ⊢
  have h2 : weigh c (fun i => (f i : ℝ)) (fun i => (g i : ℝ)) = modulus m * ((∑ i, c i * product t.x s i : ℤ) / 2 ^ r.n + r.gain / prime * S +
      (weigh c k l : ℤ)) + (∑ U, weigh c (fun i => slip (modulus m) ((t.known U).1 i, (t.spread U).1 i))
        (fun i => slip (modulus m) ((t.known U).2.1 i, (t.spread U).2.1 i)) +
      weigh c (fun i => off (modulus m) (t.reply.1 i)) fun i => off (modulus m) (t.reply.2.1 i)) +
      weigh c (fun i => slip (modulus m) (t.hidden.1 i, υ.1 i)) fun i => slip (modulus m) (t.hidden.2.1 i, υ.2.1 i) := by
    simp only [hf, hg, hk, hl, weigh_add, weigh_sum]
    congr 2
    have : ∑ i : Fin 128, weight c i * (r.gain * gram s (i.castLE (by norm_num))) = r.gain * S := by
      rw [← hS, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [weigh_mul, weigh_cast, weigh, sum_ratio, sum_ratio, this, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    ring
  refine ⟨weigh c k l + n, fun j => ?_⟩
  have L0 := r.circle_pos
  have hθ' : logRatio r (shift c s) t.x / r.circle = -((∑ i, c i * product t.x s i : ℤ) / 2 ^ r.n + S / (2 * r.k₁ * q)) := by
    rw [hθ, neg_mul, neg_div, mul_div_cancel_left₀ _ L0.ne']
  have hb : ((t.at c v υ E).base : ℝ) = t.reply.2.2.val + (∑ U, slip (2 ^ 22) ((t.known U).2.2, (t.spread U).2.2) +
      2 ^ 22 * (∑ U, ((t.known U).2.2.val : ℝ)) / modulus m + (slip (2 ^ 22) (a, υ.2.2) + 2 ^ 22 * a.val / modulus m)) := by
    simp only [slip, sum_sub_distrib, ← sum_div, ← mul_sum]
    rw [at_base, ← ha, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [h2, gain_eq] at h1
  rw [hθ', Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, r.width_cast, hb, h1]
  simp only [Cover.error, Piece.error, Attempt.hiddenError, sum_sub_distrib, ← sum_div, ← ha]
  rw [show off (modulus m) t.reply.2.2 = near (modulus m) t.reply.2.2 - modulus m * t.reply.2.2.val / (2 ^ 22 : ℕ) from rfl]
  have G0 := r.cells_pos
  generalize (prime : ℝ) = P, (∑ i, c i * product t.x s i : ℤ) = I
  push_cast
  field_simp
  ring

end MoulinTables.Two
