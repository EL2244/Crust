import MoulinTables.Proof.Moment.Model

/-! # Exponentials, weights and the excess of the power are bounded soundly -/
noncomputable section
namespace MoulinTables.Moment
open Finset Real
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

theorem shift_le (a p : ℕ) : ((a >>> p : ℕ) : ℝ) ≤ a / 2 ^ p := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.cast_div_le.trans (by push_cast; exact le_rfl)
theorem le_shift (a p : ℕ) : (a : ℝ) / 2 ^ p ≤ (a >>> p : ℕ) + 1 := by
  have := le_div_succ a (2 ^ p) (by positivity)
  rw [Nat.shiftRight_eq_div_pow]; simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using this

/-- The series in Horner's form. -/
def hor (y : ℝ) : ℕ → ℝ → ℝ | 0, x => x | k + 1, x => hor y k (1 + x * y / (k + 1))
theorem series_lo {z : ℕ} {y : ℝ} (hz : z ≤ U * y) : ∀ (k s : ℕ) (x : ℝ), s ≤ U * x → series 0 z k s ≤ U * hor y k x
  | 0, _, _, h => h
  | k + 1, s, x, h => by
    rw [series, force_eq, hor]
    refine series_lo hz k _ _ ?_
    have u := U_pos
    have a : (((s * z) >>> 320 / (k + 1) : ℕ) : ℝ) ≤ ((s * z) >>> 320 : ℕ) / (k + 1) := Nat.cast_div_le.trans (by push_cast; exact le_rfl)
    have b := shift_le (s * z) 320
    have c := mul_le_mul h hz (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h)
    have d : ((s * z : ℕ) : ℝ) / 2 ^ 320 ≤ U * (x * y) := by
      rw [div_le_iff₀ (by positivity), Nat.cast_mul]; exact c.trans (le_of_eq (by unfold U; ring))
    have e : (((s * z) >>> 320 : ℕ) : ℝ) / (k + 1) ≤ U * (x * y) / (k + 1) := by gcongr; exact b.trans d
    rw [zero_mul, add_zero, Nat.cast_add, one_cast]
    calc _ ≤ U + U * (x * y) / (k + 1) := by linarith
      _ = _ := by ring
theorem series_hi {z : ℕ} {y : ℝ} (hy : 0 ≤ y) (hz : U * y ≤ z) : ∀ (k s : ℕ) (x : ℝ), 0 ≤ x → U * x ≤ s → U * hor y k x ≤ series 1 z k s
  | 0, _, _, _, h => h
  | k + 1, s, x, hx, h => by
    rw [series, force_eq, hor]
    refine series_hi hy hz k _ _ (by positivity) ?_
    have u := U_pos
    have a := le_div_succ ((s * z) >>> 320) (k + 1) (by omega)
    have b := le_shift (s * z) 320
    have c := mul_le_mul h hz (by positivity) (Nat.cast_nonneg _)
    have d : U * (x * y) ≤ ((s * z : ℕ) : ℝ) / 2 ^ 320 := by
      rw [le_div_iff₀ (by positivity), Nat.cast_mul]; exact le_trans (le_of_eq (by unfold U; ring)) c
    rw [Nat.cast_add, Nat.cast_add, one_cast]
    rw [Nat.cast_add ((s * z) >>> 320 / (k + 1)), Nat.cast_add k, Nat.cast_one] at a
    generalize (((s * z) >>> 320 / (k + 1) : ℕ) : ℝ) = r at a ⊢
    generalize (((s * z) >>> 320 : ℕ) : ℝ) = t at a b
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : U * (x * y) / (k + 1) ≤ (t + 1) / (k + 1) := by gcongr; exact d.trans b
    have f : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [add_div] at e
    calc _ = U + U * (x * y) / (k + 1) := by ring
      _ ≤ _ := by push_cast; linarith
theorem squares_lo (p : ℕ) : ∀ (k s : ℕ) (x : ℝ), s ≤ 2 ^ p * x → squares 0 p k s ≤ 2 ^ p * x ^ 2 ^ k
  | 0, _, _, h => by simpa [squares] using h
  | k + 1, s, x, h => by
    rw [squares, force_eq, pow_succ' 2 k, pow_mul]
    refine squares_lo p k _ _ ?_
    have c := mul_le_mul h h (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h)
    rw [add_zero]
    refine (shift_le _ _).trans ?_
    rw [div_le_iff₀ (by positivity), Nat.cast_mul]; exact c.trans (le_of_eq (by ring))
theorem squares_hi (p : ℕ) : ∀ (k s : ℕ) (x : ℝ), 0 ≤ x → 2 ^ p * x ≤ s → 2 ^ p * x ^ 2 ^ k ≤ squares 1 p k s
  | 0, _, _, _, h => by simpa [squares] using h
  | k + 1, s, x, hx, h => by
    rw [squares, force_eq, pow_succ' 2 k, pow_mul]
    refine squares_hi p k _ _ (by positivity) ?_
    have c := mul_le_mul h h (by positivity) (Nat.cast_nonneg _)
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (le_shift _ _)
    rw [le_div_iff₀ (by positivity), Nat.cast_mul]; exact le_trans (le_of_eq (by ring)) c

theorem exp_split (y : ℝ) : exp y = exp (y / 2 ^ 20) ^ 2 ^ 20 := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring
theorem expLo_le (a b : ℕ) : expLo a b ≤ U * exp (a / b) := by
  rw [expLo, force_eq, exp_split]
  have y0 : (0 : ℝ) ≤ a / b / 2 ^ 20 := by positivity
  refine squares_lo 320 20 _ _ ((series_lo (y := a / b / 2 ^ 20) ?_ 10 one 1 (by rw [one_cast, mul_one])).trans ?_)
  · exact Nat.cast_div_le.trans (le_of_eq (by unfold U; push_cast; ring))
  · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg y0 11)) U_pos.le
    generalize (a : ℝ) / b / 2 ^ 20 = y
    simp only [hor, sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
theorem le_expHi {a b : ℕ} (hb : 0 < b) (h : a ≤ b * 2 ^ 19) : U * exp (a / b) ≤ expHi a b := by
  rw [expHi, force_eq, exp_split]
  have y0 : (0 : ℝ) ≤ a / b / 2 ^ 20 := by positivity
  have y1 : (a : ℝ) / b / 2 ^ 20 ≤ 1 := by
    have : (a : ℝ) ≤ b * 2 ^ 19 := by exact_mod_cast h
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_div, div_le_one (by positivity)]; nlinarith
  refine squares_hi 320 20 _ _ (exp_pos _).le (le_trans ?_ (series_hi y0 ?_ 11 (2 * one) 2 zero_le_two (by push_cast; rw [one_cast, mul_comm])))
  · refine mul_le_mul_of_nonneg_left ((exp_bound' y0 y1 (n := 11) (by norm_num)).trans ?_) U_pos.le
    generalize (a : ℝ) / b / 2 ^ 20 = y at y0
    have := pow_nonneg y0 11
    simp only [hor, sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring_nf; linarith
  · exact le_trans (le_of_eq (by unfold U; push_cast; ring)) (le_div_succ _ _ hb)

theorem expSound : ExpSound := by
  intro p n d hd
  have u := U_pos
  have flip {p n : ℕ} (h : p ≤ n) : exp (((p : ℝ) - n) / d) = (exp ((n - p : ℕ) / d))⁻¹ := by
    rw [← exp_neg, Nat.cast_sub h]; congr 1; ring
  constructor
  · unfold lower
    split_ifs with h f
    · rw [← Nat.cast_sub h]; exact expLo_le _ _
    · have f : n ≤ p + d * 2 ^ 19 := of_decide_eq_true f
      have e := le_expHi (a := n - p) hd (by omega)
      have x := exp_pos (((n - p : ℕ) : ℝ) / d)
      rw [flip (by omega)]
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_mul, one_cast]
      calc _ ≤ U * U / (U * exp ((n - p : ℕ) / d)) := by gcongr
        _ = _ := by field_simp
    · rw [Nat.cast_zero]; positivity
  · intro f
    have f : p ≤ n + d * 2 ^ 19 := of_decide_eq_true f
    unfold upper
    split_ifs with h
    · have x := exp_pos (((n - p : ℕ) : ℝ) / d)
      have m0 : 0 < max (expLo (n - p) d) 1 := lt_max_of_lt_right one_pos
      have m : ((max (expLo (n - p) d) 1 : ℕ) : ℝ) ≤ U * exp ((n - p : ℕ) / d) := by
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (expLo_le _ _) (one_le_mul_of_one_le_of_one_le (by unfold U; exact one_le_pow₀ one_le_two) (one_le_exp (by positivity)))
      refine le_trans ?_ (le_div_succ _ _ m0)
      have m1 : (0 : ℝ) < (max (expLo (n - p) d) 1 : ℕ) := by exact_mod_cast m0
      rw [flip h, Nat.cast_mul, one_cast]
      calc _ = U * U / (U * exp ((n - p : ℕ) / d)) := by field_simp
        _ ≤ _ := by gcongr
    · rw [← Nat.cast_sub (by omega)]; exact le_expHi hd (by omega)

/-! ## The excess of the power -/
theorem weighted_geom (y : ℝ) : ∀ n : ℕ, (y - 1) ^ 2 * ∑ j ∈ range n, ((n : ℝ) - j) * y ^ j = y ^ (n + 1) - 1 - (n + 1) * (y - 1)
  | 0 => by simp
  | n + 1 => by
    have e : ∑ j ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - j) * y ^ j = ∑ j ∈ range n, ((n : ℝ) - j) * y ^ j + ∑ j ∈ range (n + 1), y ^ j := by
      rw [sum_range_succ, sum_range_succ, ← add_assoc, ← sum_add_distrib]
      congr 1
      · exact sum_congr rfl fun j _ => by push_cast; ring
      · push_cast; ring
    have g := geom_sum_mul y (n + 1)
    rw [e, mul_add, weighted_geom y n, sq, mul_assoc, mul_comm (y - 1) (∑ j ∈ range (n + 1), y ^ j), g]
    push_cast; ring
theorem bend_eq (l : ℝ) : bend l = (l - 1) ^ 2 * phi l := by
  have := weighted_geom l 255
  rw [bend, phi]; norm_num at this ⊢; linarith
theorem phi_mono {l y : ℝ} (h0 : 0 ≤ l) (h : l ≤ y) : phi l ≤ phi y := sum_le_sum fun j hj => by
  have : (j : ℝ) ≤ 255 := by exact_mod_cast (mem_range.1 hj).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h j) (by linarith)
theorem phi_at {X : ℤ} (hX : X ≠ 0) (h : 0 ≤ 1 + (X : ℝ) / 2 ^ 128) : phi (1 + X / 2 ^ 128) ≤
    ((((squares 1 128 8 (2 ^ 128 + X).toNat : ℕ) : ℤ) - 2 ^ 128 - 256 * X) * 2 ^ 128 / (X * X) + 1 : ℤ).toNat := by
  have s := squares_hi 128 8 (2 ^ 128 + X).toNat _ h (by
    have : ((2 ^ 128 + X : ℤ) : ℝ) ≤ (((2 ^ 128 + X).toNat : ℤ) : ℝ) := Int.cast_le.2 (Int.self_le_toNat _)
    rw [Int.cast_natCast] at this
    exact le_trans (le_of_eq (by push_cast; ring)) this)
  generalize squares 1 128 8 (2 ^ 128 + X).toNat = Y at s ⊢
  have x0 : 0 < X * X := mul_self_pos.2 hX
  have d := Int.lt_ediv_add_one_mul_self (((Y : ℤ) - 2 ^ 128 - 256 * X) * 2 ^ 128) x0
  have t := Int.self_le_toNat (((Y : ℤ) - 2 ^ 128 - 256 * X) * 2 ^ 128 / (X * X) + 1)
  generalize (((Y : ℤ) - 2 ^ 128 - 256 * X) * 2 ^ 128 / (X * X) + 1) = r at d t ⊢
  have d' : ((Y : ℝ) - 2 ^ 128 - 256 * X) * 2 ^ 128 ≤ r * (X * X) := by exact_mod_cast d.le
  have t' : (r : ℝ) ≤ r.toNat := by rw [← Int.cast_natCast]; exact Int.cast_le.2 t
  have x1 : (0 : ℝ) < X * X := by exact_mod_cast x0
  have b := bend_eq (1 + X / 2 ^ 128)
  rw [bend, show (2 : ℕ) ^ 8 = 256 from rfl] at *
  refine le_trans (le_of_mul_le_mul_right (le_trans ?_ d') x1) t'
  generalize (1 + (X : ℝ) / 2 ^ 128) ^ 256 = w at s b
  generalize phi (1 + (X : ℝ) / 2 ^ 128) = φ at b
  calc φ * (X * X) = (2 ^ 128 * w - 2 ^ 128 - 256 * X) * 2 ^ 128 := by linear_combination (-(2 : ℝ) ^ 256) * b
    _ ≤ _ := by gcongr
theorem phiSound : PhiSound := by
  refine ⟨bend_eq, fun X l h0 h => ?_⟩
  rw [phiHi, forceI_eq, force_eq]
  split_ifs with c
  · have : (X : ℝ) ≤ ((2 ^ 108 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
    have h' : l ≤ 1 + ((2 ^ 108 : ℤ) : ℝ) / 2 ^ 128 := h.trans (by gcongr)
    exact (phi_mono h0 h').trans (phi_at (by positivity) (h0.trans h'))
  · exact (phi_mono h0 h).trans (phi_at (by rintro rfl; exact c (by norm_num)) (h0.trans h))

/-! ## Weights -/
theorem shrink (a : ℕ) : ((a - (a >>> 200 + 1) : ℕ) : ℝ) ≤ a * (1 - 1 / 2 ^ 250) := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rcases le_total (a >>> 200 + 1) a with h | h
  · have := le_shift a 200
    have : (a : ℝ) / 2 ^ 250 ≤ a / 2 ^ 200 := by gcongr <;> norm_num
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, mul_sub, mul_one, mul_one_div]; linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact mul_nonneg a0 (by norm_num)
theorem grow (a : ℕ) : a * (1 + 1 / 2 ^ 250 : ℝ) ≤ (a + a >>> 200 + 1 : ℕ) := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have := le_shift a 200
  have : (a : ℝ) / 2 ^ 250 ≤ a / 2 ^ 200 := by gcongr <;> norm_num
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_one_div]; linarith
theorem exp_cut {p n d : ℕ} (hd : 0 < d) (h : p ≤ n) : exp (((p : ℝ) - n) / d) ≤ 1 / 2 ^ ((n - p) * 144 / (100 * d)) := by
  have k : (((n - p) * 144 / (100 * d) : ℕ) : ℝ) ≤ (n - p) / d * 1.44 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    have : (d : ℝ) ≠ 0 := by positivity
    push_cast [Nat.cast_sub h]; field_simp; ring
  have y : (0 : ℝ) ≤ (n - p) / d := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)) (Nat.cast_nonneg _)
  generalize (n - p) * 144 / (100 * d) = j at k ⊢
  rw [one_div, ← exp_log two_pos, ← exp_nat_mul, ← exp_neg, exp_le_exp, show ((p : ℝ) - n) / d = -((n - p) / d) by ring]
  have := mul_le_mul k log_two_lt_d9.le (log_nonneg one_le_two) (by positivity)
  linarith

theorem weightSound : WeightSound := by
  intro S i X out k ok e
  obtain ⟨d1, d2, -⟩ := ok
  simp only [Setup.weight, force_eq] at e
  have ab : ((i : ℤ) - S.last).natAbs = i - S.last + (S.last - i) := by omega
  have sq' : ((i : ℝ) - S.last) ^ 2 = ((i - S.last + (S.last - i) : ℕ) : ℝ) * (i - S.last + (S.last - i) : ℕ) := by
    rw [← ab, ← sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]; push_cast; rfl
  have mass : massOf S.masses S.bits (i - S.last) =
      (S.masses.getD (i - S.last + (S.last - i)) 0 * if i - S.last + (S.last - i) = 0 then 2 else 1 : ℕ) / 2 ^ (S.bits + 1) := by
    rw [massOf, ab]
    by_cases z : (i : ℤ) - S.last = 0
    · rw [if_pos z, if_pos (by omega)]; push_cast; field_simp; ring
    · rw [if_neg z, if_neg (by omega), mul_one]
  generalize i - S.last + (S.last - i) = x at e sq' mass
  generalize (S.masses.getD x 0 * if x = 0 then 2 else 1) = M at e mass
  have hd : 0 < S.a₁d * S.a₂d * 2 ^ 28 := by positivity
  have ex : S.a₁ * ((i : ℝ) - S.last) ^ 2 - S.a₂ * (X / 2 ^ 14) ^ 2 =
      (((S.a₁n * S.a₂d * (x * x) * 2 ^ 28 : ℕ) : ℝ) - (S.a₂n * S.a₁d * (X * X) : ℕ)) / (S.a₁d * S.a₂d * 2 ^ 28 : ℕ) := by
    have : (S.a₁d : ℝ) ≠ 0 := by positivity
    have : (S.a₂d : ℝ) ≠ 0 := by positivity
    rw [sq', Setup.a₁, Setup.a₂]; push_cast; field_simp; ring
  obtain ⟨p, ep⟩ : ∃ p, S.a₁n * S.a₂d * (x * x) * 2 ^ 28 = p := ⟨_, rfl⟩
  obtain ⟨n, en⟩ : ∃ n, S.a₂n * S.a₁d * (X * X) = n := ⟨_, rfl⟩
  simp only [ep, en] at e ex
  obtain ⟨d, ed⟩ : ∃ d, S.a₁d * S.a₂d * 2 ^ 28 = d := ⟨_, rfl⟩
  simp only [ed] at e ex hd
  have u := U_pos
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have close {lo hi : ℕ} (h1 : lo ≤ M * (U * exp (((p : ℝ) - n) / d)) / 2 ^ (S.bits + 1)) (h2 : M * (U * exp (((p : ℝ) - n) / d)) / 2 ^ (S.bits + 1) ≤ hi)
      (μ) (hμ : S.Near μ) : ((lo - (lo >>> 200 + 1) : ℕ) : ℝ) ≤ U * (μ (i - S.last) * exp (((p : ℝ) - n) / d)) ∧
        U * (μ (i - S.last) * exp (((p : ℝ) - n) / d)) ≤ (hi + hi >>> 200 + 1 : ℕ) := by
    have h := abs_le.1 (hμ (i - S.last))
    rw [mass] at h
    have w := mul_pos u (exp_pos (((p : ℝ) - n) / d))
    rw [mul_left_comm]
    generalize U * exp (((p : ℝ) - n) / d) = W at h1 h2 w ⊢
    constructor
    · calc _ ≤ (lo : ℝ) * (1 - 1 / 2 ^ 250) := shrink lo
        _ ≤ M * W / 2 ^ (S.bits + 1) * (1 - 1 / 2 ^ 250) := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = (M / 2 ^ (S.bits + 1) - M / 2 ^ (S.bits + 1) / 2 ^ 250) * W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h.1]) w.le
    · calc _ ≤ (M / 2 ^ (S.bits + 1) + M / 2 ^ (S.bits + 1) / 2 ^ 250) * W := mul_le_mul_of_nonneg_right (by linarith [h.2]) w.le
        _ = M * W / 2 ^ (S.bits + 1) * (1 + 1 / 2 ^ 250) := by ring
        _ ≤ (hi : ℝ) * (1 + 1 / 2 ^ 250) := mul_le_mul_of_nonneg_right h2 (by norm_num)
        _ ≤ _ := grow hi
  simp only [ex]
  split_ifs at e with c
  · refine ⟨_, _, e, fun μ hμ => ?_⟩
    have := close (lo := 0) (hi := (M * one) >>> (S.bits + 1 + (n - p) * 144 / (100 * d)) + 1) (by rw [Nat.cast_zero]; positivity) (by
      rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ (le_shift _ _)
      rw [Nat.cast_mul, one_cast, pow_add _ (S.bits + 1)]
      calc _ ≤ M * (U * (1 / 2 ^ ((n - p) * 144 / (100 * d)))) / 2 ^ (S.bits + 1) := by gcongr; exact exp_cut hd c.1
        _ = _ := by field_simp) μ hμ
    simpa only [Nat.zero_sub] using this
  · rw [Bool.and_eq_true] at e
    obtain ⟨l, h⟩ := expSound p n d hd
    refine ⟨_, _, e.2, fun μ hμ => close ((shift_le _ _).trans ?_) ?_ μ hμ⟩
    · rw [Nat.cast_mul]; gcongr
    · rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ (le_shift _ _)
      rw [Nat.cast_mul]; gcongr; exact h e.1

end MoulinTables.Moment
