import Pingo.Squares.Main
import Pingo.Relation.Witness.Scene

/-! # The key check in integers can pass, and it can fail

At the row 5 of 5 take a rest of constant polynomials, whose values at all roots are equal, so that `κ` is constant and has no
spread. With the constants 128 in the first part and 32 in the second the program returns a `κ`, and with four times these
constants it returns nothing. Two further controls read the test of line 4 alone, with a `κ` that is not constant. -/
noncomputable section
namespace Pingo.Squares.Witness
open Finset Coin Relation Relation.Witness Real

theorem sum_wave {t : ℕ} (h0 : 0 < t) (h1 : t < 256) : ∑ k : Fin 128, wave k t = 0 := by
  have key (θ : ℝ) (n : ℕ) : 2 * sin θ * ∑ k ∈ range n, cos ((2 * k + 1) * θ) = sin (2 * n * θ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, show 2 * (n + 1 : ℕ) * θ = (2 * n + 1) * θ + θ by push_cast; ring,
        show 2 * n * θ = (2 * n + 1) * θ - θ by ring, sin_add, sin_sub]; ring
  have h := key (π * t / 256) 128
  have hs : 0 < sin (π * t / 256) := sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by norm_num)]; exact mul_lt_mul_of_pos_left (by exact_mod_cast h1) pi_pos)
  rw [show 2 * (128 : ℕ) * (π * t / 256) = t * π by push_cast; ring, sin_nat_mul_pi, mul_eq_zero] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => wave k t), ← h.resolve_left (by positivity)]
  exact sum_congr rfl fun k _ => by rw [wave]; congr 1; push_cast; ring

theorem cosine_zero : cosine 0 = 2 ^ 120 := by
  rw [cosine, Nat.cast_zero, mul_zero, zero_div, cos_zero, mul_one, show (2 : ℝ) ^ 120 = ((2 ^ 120 : ℤ) : ℝ) by norm_num,
    round_intCast]

theorem atRoots_flat {a : Fin 128 → ℤ} (h : ∀ t, t ≠ 0 → a t = 0) (k : Fin 128) : atRoots a k = 2 ^ 120 * a 0 := by
  rw [atRoots, sum_eq_single 0 (fun t _ ht => by rw [h t ht, zero_mul]) (by simp), Fin.val_zero, mul_zero, cosine_zero]; ring

theorem spin_flat {a b : Fin 256 → ℤ} (ha : ∀ t, t ≠ 0 → a t = 0) (hb : ∀ t, t ≠ 0 → b t = 0) (t : Fin 256) :
    spin a b t = if t = 0 then a 0 * b 0 else 0 := by
  rw [spin, sum_eq_single 0 (fun e _ he => by rw [hb e he, mul_zero]) (by simp), if_pos (Fin.zero_le t), sub_zero, Int.cast_id]
  split_ifs with h
  · rw [h]
  · rw [ha t h, zero_mul]

/-- A goal that is the same at all roots gives a constant `κ` just above it. -/
theorem shaped_flat {r : Row} {x : Fin 11 → Fin 256 → ℤ} {D g : ℤ} (h : ∀ k, goal r x D k = g) (h0 : 0 ≤ g) (h1 : g ≤ 2 ^ 60) :
    (∀ t, t ≠ 0 → shaped r x D t = 0) ∧ 0 ≤ shaped r x D 0 ∧ 2 ^ 32 * shaped r x D 0 ≤ g + 2 ^ 32 := by
  have d : ∀ t, t ≠ 0 → draft r x D t = 0 := fun t ht => by
    have a1 : |((∑ k : Fin 128, cosine ((2 * k + 1) * t) : ℤ) : ℝ)| ≤ 64 := by
      rw [← sub_zero (Int.cast _), ← mul_zero (2 ^ 120 : ℝ), ← sum_wave (t := t) (Fin.pos_iff_ne_zero.2 ht) (by omega), mul_sum,
        Int.cast_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 / 2) fun k _ => ?_).trans_eq (by simp; norm_num))
      rw [abs_sub_comm]; exact abs_sub_round _
    have a2 : |∑ k : Fin 128, cosine ((2 * k + 1) * t)| ≤ 64 := by exact_mod_cast a1
    have a3 : |g * ∑ k : Fin 128, cosine ((2 * k + 1) * t)| ≤ 2 ^ 60 * 64 := by
      rw [abs_mul, abs_of_nonneg h0]; gcongr
    simp only [draft, fromRoots, h, ← mul_sum]
    rw [abs_le] at a3; omega
  have d0 : draft r x D 0 = (g * 2 ^ 127 + 2 ^ 158) / 2 ^ 159 := by
    simp only [draft, fromRoots, h, Fin.val_zero, mul_zero, cosine_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2; push_cast; ring
  refine ⟨fun t ht => by rw [shaped, if_neg ht, d t ht, add_zero], ?_⟩
  simp only [shaped, h, atRoots_flat d, sup'_const, if_true]
  omega

/-- The rest, at the scale `D = 1,024`. -/
def flat (m : ℤ) (j : Fin 11) (t : Fin 256) : ℤ := if t = 0 then m * 1024 * if j.val < 5 then 128 else 32 else 0

theorem load_flat (m : ℤ) (t : Fin 128) (ht : t ≠ 0) : load row (flat m) 1024 t = 0 := by
  have h : (t.castLE (by omega) : Fin 256) ≠ 0 := fun e => ht (Fin.ext (by simpa using congrArg Fin.val e))
  have : ∀ j, spin (flat m j) (adjoint (flat m j)) (t.castLE (by omega)) = 0 := fun j => by
    rw [spin_flat (a := flat m j) (fun t ht => if_neg ht) (fun t ht => by rw [adjoint, if_neg ht, flat, if_neg (neg_ne_zero.2 ht), neg_zero]),
      if_neg h]
  simp [load, energy, this]

/-- **The check can pass.** -/
theorem shape_met : dev row ≤ 0.17 ∧ Wide row ∧ ∃ κ, shape row (flat 1) 1024 = some κ := by
  refine ⟨row_tuned.deviation, (rowsWide row List.mem_cons_self).1, _, if_pos ⟨by decide +kernel, by decide +kernel, ?_⟩⟩
  have hδ := Scores.Proof.delta_mem
  have ϖ : varpi ≤ 6051200 := by rw [varpi, div_le_iff₀ Scores.Proof.delta_pos]; linarith [hδ.1]
  have ϖ0 := varpi_pos
  have ω : reserve row ≤ 0.011 := by
    rw [reserve, show variance row true = 131095094 by decide +kernel, show variance row false = 4408333333 by decide +kernel]
    norm_num
  have b1 : ⌈varpi ^ 2 / (1 - reserve row)⌉ ≤ 37100000000000 := Int.ceil_le.2 (by
    rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith)
  have b0 : 0 ≤ ⌈varpi ^ 2 / (1 - reserve row)⌉ := Int.ceil_nonneg (div_nonneg (sq_nonneg _) (by linarith))
  have b2 : ⌈2 ^ 22 * varpi⌉ ≤ 2 ^ 45 := Int.ceil_le.2 (by push_cast; linarith)
  have F : 0 ≤ load row (flat 1) 1024 0 ∧ load row (flat 1) 1024 0 ≤ 101 * 10 ^ 30 := by decide +kernel
  have e : ∀ k, goal row (flat 1) 1024 k = goal row (flat 1) 1024 0 := fun k => by simp only [goal, atRoots_flat (load_flat 1)]
  have g : 0 ≤ goal row (flat 1) 1024 0 ∧ goal row (flat 1) 1024 0 ≤ 54000 * 2 ^ 32 := by
    rw [goal, atRoots_flat (load_flat 1), Int.mul_ediv_cancel_left _ (by norm_num), 
      max_eq_left (show 0 ≤ load row (flat 1) 1024 0 + 512 by omega)]
    have a1 := mul_le_mul (show load row (flat 1) 1024 0 + 512 ≤ 101 * 10 ^ 30 + 512 by omega) b1 b0 (by norm_num)
    have a0 := mul_nonneg (show 0 ≤ load row (flat 1) 1024 0 + 512 by omega) b0
    generalize (load row (flat 1) 1024 0 + 512) * _ = X at *
    have a2 : isqrt (X / 2 ^ 56) < 54000 * 2 ^ 32 := isqrt_lt (by omega) (by norm_num) (by omega)
    have a3 := isqrt_nonneg (X / 2 ^ 56)
    omega
  obtain ⟨k1, k2, k3⟩ := shaped_flat e g.1 (by omega)
  have w : ∀ t, t ≠ 0 → whole (shaped row (flat 1) 1024) t = 0 := fun t ht => by
    have : t.val ≠ 0 := fun e => ht (Fin.ext e)
    unfold whole
    split_ifs
    · exact k1 _ fun e => this (congrArg Fin.val e)
    · rw [k1 _ fun e => by have := congrArg Fin.val e; simp at this; omega, neg_zero]
    · rfl
  have w0 : whole (shaped row (flat 1) 1024) 0 = shaped row (flat 1) 1024 0 := rfl
  have k4 := mul_le_mul (show shaped row (flat 1) 1024 0 ≤ 54001 by omega) (show shaped row (flat 1) 1024 0 ≤ 54001 by omega) k2
    (by norm_num)
  simp only [Spread, spin_flat w w, w0, if_true, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq',
    mem_univ, sub_self, mul_zero]
  exact ⟨by rw [show (row.Bt : ℤ) = 398162 from rfl]; omega, sq_nonneg _⟩

/-- **The check can fail.** -/
theorem shape_refuses : shape row (flat 4) 1024 = none := by
  rcases h : shape row (flat 4) 1024 with _ | κ
  · rfl
  have hw := (rowsWide row List.mem_cons_self).1
  have hp := (shaped' row (flat 4) 1024 0 row_tuned.deviation hw (by norm_num)).2.1 κ h
  set p : Part := ⟨0, fun j t => flat 4 j t / (1024 : ℤ), κ⟩
  obtain ⟨-, -, h1, h2⟩ := hp
  have ω : 0 ≤ (p.checked row).reserve ∧ (p.checked row).reserve < 1 := by
    show 0 ≤ max _ _ ∧ max _ _ < 1
    norm_num [variances, row]
  have h3 : ∀ j, 0.0001 ≤ (p.checked row).kappaSq j := fun j => by
    have a1 : Glaze.value ((p.checked row).poly 5) j = 128 := by
      rw [Glaze.value, sum_eq_single 0 (fun k _ hk => by simp [Part.checked, p, flat, hk]) (by simp)]
      norm_num [Part.checked, p, flat]
    have a2 : (p.checked row).dev 5 ^ 2 = 131095094 := by
      show √(variances row).2 ^ 2 = _
      rw [show (variances row).2 = 131095094 by norm_num [variances, row], Real.sq_sqrt (by norm_num)]
    have a3 := single_le_sum (f := fun i => ‖Glaze.value ((p.checked row).poly i) j‖ ^ 2 / (p.checked row).dev i ^ 2)
      (fun _ _ => by positivity) (mem_univ 5)
    have a4 := h1 j
    rw [div_le_iff₀ (sub_pos.2 ω.2), Glaze.Checked.load] at a4
    have a5 : 0 ≤ (p.checked row).kappaSq j * (p.checked row).reserve := mul_nonneg (sq_nonneg _) ω.1
    simp only [a1, a2] at a3
    norm_num at a3 ⊢
    linarith
  have h4 := Glaze.Proof.avg_mono h3
  have h5 : 0 ≤ Glaze.sd (p.checked row).kappaSq := Real.sqrt_nonneg _
  have h6 : (p.checked row).len ^ 2 ≤ 0.066 ^ 2 := by
    have hδ := Scores.Proof.delta_mem
    have : dev row = 398162 * delta / 2 ^ 14 := dev_eq row
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) varpi_pos.le) (show dev row ≤ _ by linarith [hδ.2]) 2
  rw [Glaze.Proof.avg_const] at h4
  exact absurd h2 (not_le.2 (by linarith))

/-- **A `κ` with 128 nonzero coefficients passes the test of line 4.** -/
theorem spread_met : Spread row kappa := by unfold Spread; decide +kernel

/-- A `κ` with two nonzero coefficients. -/
def wavy (t : Fin 128) : ℤ := if t = 0 then 40000 else if t = 1 then 15000 else 0

/-- **The spread is read.** The mean of `κ²` leaves room, and the test refuses. -/
theorem spread_refuses : 49 * spin (whole wavy) (whole wavy) 0 < row.Bt ^ 2 ∧ ¬Spread row wavy := by
  unfold Spread; decide +kernel

end Pingo.Squares.Witness
