import RimeCapped.Proof.Rows.CostsProgram
/-! # The costs at one level lie under the computed bounds -/
namespace RimeCapped.Rows
open Real MeasureTheory ProbabilityTheory RimeCapped.Num

attribute [local irreducible] up expUp plusUp bendUp placeDown

theorem cast_half {x : ℚ} (h : x ≤ 1 / 2) : (x : ℝ) ≤ 1 / 2 := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
theorem real_le_up {y : ℝ} {x : ℚ} (h : y ≤ x) : y ≤ up x := h.trans (by exact_mod_cast le_up x)

/-- The choices agree with the numbers of the program. -/
structure Setting.Fits (s : Setting) (κ : Choice) : Prop where
  share : κ.ζ' = 1 / 2 ^ 8
  order : κ.a = s.a
  split : κ.R = s.R
  threshold : κ.Γ0 = s.Γ
  test : κ.d0 = 1 / 2 ^ 57
  eps : 0 ≤ κ.ε ∧ κ.ε ≤ 1 / 2 ^ 250
  en : 0 ≤ κ.en ∧ κ.en ≤ enUp
  lo : 1 < s.lo ∧ (s.lo : ℝ) ≤ exp s.l
  hi : exp s.l ≤ s.hi
  signs : 0 ≤ s.a ∧ s.a ≤ 2 ^ 60 ∧ 0 ≤ s.R

variable {s : Setting} {κ : Choice} (tails : Tails) (f : s.Fits κ) {v : ℚ} (hv : 0 < v) (hx : 0 < placeDown v s.l)
include tails f hv hx

theorem clip_le : 0 ≤ κ.clip (exp s.l) √v ∧ κ.clip (exp s.l) √v ≤ s.clip v := by
  have h := (tails κ v s.l s.a f.share f.order f.signs.1 hv hx).1
  have i0 : 0 ≤ ∫ z, max (κ.wide (exp s.l) √v z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  have m0 := (exp_pos (s.l : ℝ)).le
  rw [Choice.clip, f.test]
  refine ⟨mul_nonneg f.en.1 (by positivity), real_le_up ?_⟩
  push_cast
  refine mul_le_mul f.en.2 (add_le_add h ?_) (by positivity) (f.en.1.trans f.en.2)
  rw [mul_one_div]; exact div_le_div_of_nonneg_right f.hi (by positivity)

theorem flag_le {y : ℚ} (hy : y = up (s.a * (1 / 2 ^ 200 + enUp * s.clip v))) (hp : s.flagPower y < 2 ^ 64) :
    κ.R * κ.flagCost (exp s.l) √v ≤ s.flag y := by
  obtain ⟨c0, c1⟩ := clip_le tails f hv hx
  have a0 : (0 : ℝ) ≤ s.a := by exact_mod_cast f.signs.1
  have R0 : (0 : ℝ) ≤ s.R := by exact_mod_cast f.signs.2.2
  have lo : (0 : ℝ) < s.lo - 1 := by have : (1 : ℝ) < s.lo := by exact_mod_cast f.lo.1
                                     linarith
  have lo' : (s.lo : ℝ) - 1 ≤ exp s.l - 1 := by linarith [f.lo.2]
  have e := f.eps; have n := f.en
  simp only [Choice.flagCost, f.order, f.split]
  generalize κ.clip (exp s.l) √v = c at c0 c1 ⊢
  have u0 : 0 ≤ s.a * (3 * κ.ε + κ.en * c) := mul_nonneg a0 (add_nonneg (by linarith) (mul_nonneg n.1 c0))
  have u1 : s.a * (3 * κ.ε + κ.en * c) ≤ y := by
    rw [hy]; refine real_le_up ?_
    push_cast
    refine mul_le_mul_of_nonneg_left (add_le_add (by linarith [show (3 : ℝ) * (1 / 2 ^ 250) ≤ 1 / 2 ^ 200 by norm_num]) ?_) a0
    exact mul_le_mul n.2 c1 c0 (n.1.trans n.2)
  rw [← mul_pow]
  generalize s.a * (3 * κ.ε + κ.en * c) = u at u0 u1 ⊢
  have y0 : (0 : ℝ) ≤ y := u0.trans u1
  refine real_le_up ?_
  push_cast
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (exp_le_of_le (real_le_up ?_) hp) (exp_pos _).le (by positivity)) R0
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ u0 u1 2) (by positivity) (by linarith)
  · push_cast
    exact mul_le_mul u1 (max_le_max le_rfl (one_div_le_one_div_of_le lo lo')) (le_max_of_le_left zero_le_one) y0

theorem release_le (hv' : v ≤ 1 / 2) (hc : s.clip v ≤ 1 / 2) (hb : 0 ≤ s.bend v) :
    κ.R * max (κ.releaseCost (exp s.l) √v - κ.Γ0) 0 ≤ s.release (s.clip v) (s.bend v) := by
  obtain ⟨c0, c1⟩ := clip_le tails f hv hx
  have g := (tails κ v s.l s.a f.share f.order f.signs.1 hv hx).2
  have a0 : (0 : ℝ) ≤ s.a := by exact_mod_cast f.signs.1
  have R0 : (0 : ℝ) ≤ s.R := by exact_mod_cast f.signs.2.2
  have c2 := cast_half hc
  have b0 : (0 : ℝ) ≤ s.bend v := by exact_mod_cast hb
  have n := f.en; have m0 := exp_pos (s.l : ℝ)
  have ev : exp (√v ^ 2) ≤ 2 := by
    have v1 := cast_half hv'
    rw [sq_sqrt (by exact_mod_cast hv.le), ← exp_log two_pos]
    exact exp_le_exp.2 (by linarith [log_two_gt_d9])
  have small : 2 * s.a * s.clip v < 2 ^ 64 := by
    have := mul_le_mul f.signs.2.1 hc (by exact_mod_cast c0.trans c1) (by norm_num)
    linarith
  rw [f.split, f.threshold]
  refine real_le_up ?_
  push_cast
  refine mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right ?_ _) le_rfl) R0
  simp only [Choice.releaseCost]
  generalize ∫ z, (let y := κ.wide (exp s.l) √v z; if 0 < y then exp (-κ.a * y) - 1 + κ.a * y else 0) ∂gaussianReal 0 1 = G at g ⊢
  rw [f.order, f.test]
  generalize κ.clip (exp s.l) √v = c at c0 c1 ⊢
  refine min_le_min ?_ ?_
  · have k : exp s.l * (1 / exp s.l * G + s.a ^ 2 * (1 / 2 ^ 57) ^ 2 * exp s.l * exp (√v ^ 2) / 2) ≤ s.bend v := by
      refine real_le_up ?_
      push_cast
      have h2 : exp s.l ^ 2 * exp (√v ^ 2) ≤ (s.hi : ℝ) ^ 2 * 2 :=
        mul_le_mul (pow_le_pow_left₀ m0.le f.hi 2) ev (exp_pos _).le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ s.a ^ 2 / 2 ^ 115 by positivity)
      calc _ = G + s.a ^ 2 / 2 ^ 115 * (exp s.l ^ 2 * exp (√v ^ 2)) := by field_simp
        _ ≤ _ := by linarith [show (s.a : ℝ) ^ 2 / 2 ^ 115 * (s.hi ^ 2 * 2) = s.a ^ 2 * s.hi ^ 2 / 2 ^ 114 by ring]
    have e : exp (2 * s.a * c) ≤ expUp (2 * s.a * s.clip v) :=
      exp_le_of_le (by push_cast; exact mul_le_mul_of_nonneg_left c1 (by positivity)) small
    rw [mul_assoc (exp _ * κ.en)]
    exact (mul_le_mul_of_nonneg_left k (mul_nonneg (exp_pos _).le n.1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul e n.2 n.1 ((exp_pos _).le.trans e)) b0)
  · rw [neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ a0
    have h1 : log (1 - s.clip v) ≤ log (1 - c) := log_le_log (by linarith) (by linarith)
    have h2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - s.clip v by linarith)
    have h3 : (s.clip v : ℝ) / (1 - s.clip v) = (1 - s.clip v : ℝ)⁻¹ - 1 := by
      have : (1 - s.clip v : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith

omit hv hx in
theorem psi_sound {k : ℚ → Bool} (h : s.psi v k = true) :
    ∃ g : ℚ, κ.psi (exp s.l) √v ≤ g ∧ κ.clip (exp s.l) √v ≤ 1 / 2 ∧ k g = true := by
  simp only [Setting.psi, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hv', hx, hc, hb, hp, hf, hh⟩, hk⟩ := h
  refine ⟨_, real_le_up ?_, (clip_le tails f hv hx).2.trans (cast_half hc), hk⟩
  have F := exp_le_of_le (flag_le tails f hv hx rfl hp) hf
  have H := exp_le_of_le (release_le tails f hv hx hv' hc hb) hh
  have R0 : (0 : ℝ) ≤ κ.R := by rw [f.split]; exact_mod_cast f.signs.2.2
  have H1 : 1 ≤ exp (κ.R * max (κ.releaseCost (exp s.l) √v - κ.Γ0) 0) := one_le_exp (mul_nonneg R0 (le_max_right _ _))
  have lo : (0 : ℝ) < s.lo := by have : (1 : ℝ) < s.lo := by exact_mod_cast f.lo.1
                                 linarith
  rw [Choice.psi, exp_add]
  push_cast
  have p := exp_pos (κ.R * κ.flagCost (exp s.l) √v)
  generalize exp (κ.R * κ.flagCost (exp s.l) √v) = x at F p ⊢
  generalize exp (κ.R * max (κ.releaseCost (exp s.l) √v - κ.Γ0) 0) = y at H H1 ⊢
  have k := div_le_div₀ (mul_nonneg (p.le.trans F) (by linarith)) (mul_le_mul F (sub_le_sub_right H 1) (by linarith) (p.le.trans F)) lo f.lo.2
  calc _ = x - 1 + x * (y - 1) / exp s.l := by ring
    _ ≤ _ := by linarith

omit hv hx in
theorem walk_sound {v w : ℕ → ℚ} {k : ℚ → Bool} : ∀ (n : ℕ) (acc : ℚ), s.walk v w k n acc = true →
    (∃ S : ℚ, k S = true ∧ acc + ∑ z ∈ Finset.range n, w z * κ.psi (exp s.l) √(v z) ≤ S) ∧ ∀ z < n, κ.clip (exp s.l) √(v z) ≤ 1 / 2
  | 0, acc, h => ⟨⟨acc, h, by simp⟩, by simp⟩
  | n + 1, acc, h => by
    simp only [Setting.walk, fix_eq] at h
    obtain ⟨g, g1, g2, h⟩ := psi_sound tails f h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨S, hS, le⟩, rest⟩ := walk_sound n _ h.2
    refine ⟨⟨S, hS, ?_⟩, fun z hz => (Nat.lt_succ_iff_lt_or_eq.1 hz).elim (rest z) fun e => e ▸ g2⟩
    have w0 : (0 : ℝ) ≤ w n := by exact_mod_cast h.1
    have u : ((acc + w n * g : ℚ) : ℝ) ≤ up (acc + w n * g) := real_le_up le_rfl
    push_cast at u
    rw [Finset.sum_range_succ]
    linarith [mul_le_mul_of_nonneg_left g1 w0]
end RimeCapped.Rows
