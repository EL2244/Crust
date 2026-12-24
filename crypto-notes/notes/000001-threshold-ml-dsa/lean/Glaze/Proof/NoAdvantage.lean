import Glaze.Proof.Figures

/-! # Glaze: the whole bound with no advantage

Each term is bounded at the caps, with the count of queries left as a parameter `q`. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Proof
open Real Glaze Glaze.Terms

theorem bits_191_9 : bits 191.9 ≤ 0.536 / 2 ^ 191 := by
  have h : bits 0.9 ≤ 0.536 := bits_le 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (191.9 : ℝ) = 191 + 0.9 by norm_num, bits_add, bits_lit]
  calc (1 : ℝ) / 2 ^ 191 * bits 0.9 ≤ 1 / 2 ^ 191 * 0.536 := by gcongr
    _ = _ := by ring

theorem bits_130_7 : bits 130.7 ≤ 0.616 / 2 ^ 130 := by
  have h : bits 0.7 ≤ 0.616 := bits_le 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (130.7 : ℝ) = 130 + 0.7 by norm_num, bits_add, bits_lit]
  calc (1 : ℝ) / 2 ^ 130 * bits 0.7 ≤ 1 / 2 ^ 130 * 0.616 := by gcongr
    _ = _ := by ring

theorem le_bits_65_5 : 0.707 / 2 ^ 65 ≤ bits 65.5 := by
  have h : 0.707 ≤ bits 0.5 := le_bits 2 1 (by norm_num) (by norm_num) (by norm_num)
  rw [show (65.5 : ℝ) = 65 + 0.5 by norm_num, bits_add, bits_lit]
  calc (0.707 : ℝ) / 2 ^ 65 = 1 / 2 ^ 65 * 0.707 := by ring
    _ ≤ _ := by gcongr

variable {t : Terms}

theorem mid_nonneg (t : Terms) : 0 ≤ t.mid := by
  have := (bits_pos 6000).le; have := (bits_pos 165).le; have := (bits_pos 212).le
  have := zero_le_one.trans one_le_es
  unfold mid ε₂; positivity

theorem post_nonneg (t : Terms) : 0 ≤ t.post := by
  have := (bits_pos 221).le; have := (bits_pos 165).le
  unfold post; positivity

theorem factor_nonneg (h : 1 ≤ t.Z) : 0 ≤ t.factor :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans h) _) (pow_nonneg (zero_le_one.trans one_le_es) _))
    (exp_pos _).le

/-- With no advantage under the power, the core is at most `3 · 2⁻⁹⁰`. -/
theorem core_idle (h : t.OnRows) (hg : t.grid = 0) (hs : t.st = 0) : 0 ≤ t.core ∧ t.core ≤ 3 / 2 ^ 90 := by
  have small := (smallTerms t h).2.1
  have hZ : 1 ≤ t.Z := h.2.2.2.2.2.2.2.2.1
  have m0 := mid_nonneg t
  have p0 := post_nonneg t
  have tail : 0 ≤ (t.Qa : ℝ) * (1 / (t.P : ℝ) ^ 4 + t.T * bits 169.9) := by
    have := (bits_pos 169.9).le
    positivity
  have low : bits 192 ≤ t.post := by
    have : bits 192 ≤ bits 165 := bits_anti (by norm_num)
    have : 0 ≤ (t.Qa : ℝ) * bits 221 := mul_nonneg (Nat.cast_nonneg _) (bits_pos _).le
    unfold post; linarith
  have l := ((loss t h).2 t.post low).1
  have two : (2 : ℝ) ^ (0.465 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have m := mul_le_mul_of_nonneg_right two p0
  have e : bits 90 = 1 / 2 ^ 90 := bits_lit 90
  unfold core
  rw [hg, hs, zero_add, zero_add]
  exact ⟨add_nonneg m0 (mul_nonneg (factor_nonneg hZ) (rpow_nonneg p0 _)), by linarith⟩

/-- The bound at the caps, for at most `q` queries. -/
def idleAt (q : ℝ) : ℝ :=
  3 * q ^ 2 * (1 / 2 ^ 513) +
    ((2 ^ 64) ^ 2 * (1 / 2 ^ 256) + q ^ 2 * (1 / 2 ^ 512) + 2 ^ 64 * q * (1 / 2 ^ 508) +
      1.03 * (21 * q * (1 / 2 ^ 256) + 2 ^ 64 * (1 / 2 ^ 249) + 1 / 2 ^ 293 + 2 ^ 64 * (0.616 / 2 ^ 130) +
        1.0003 * 2 ^ 64 * (1 / 2 ^ 300))) +
    1.03 * (q * (1 / 2 ^ 248) + 1.0003 * (1 / 2 ^ 218 + (7 + 1) * q * (1 / 2 ^ 256) +
      (q * (0.536 / 2 ^ 191) + 2 * q ^ 2 * (1 / 2 ^ 384)) +
      2 ^ 64 * (2 / ((240 * 8380417 * 2 ^ 13 + 1 : ℕ) : ℝ) ^ 3 + 1 / 2 ^ 169) + 1 / 2 ^ 90) + 1.0003 * (3 / 2 ^ 90))

theorem bound_idle (h : t.OnRows) (hm : t.m ≤ 7) (R0 : 0 ≤ t.R) (R1 : t.R ≤ 1.03) (a1 : t.prf = 0) (a2 : t.mlwe₆ = 0)
    (a3 : t.rlwe = 0) (a4 : t.mlwe₃₈ = 0) (a5 : t.grid = 0) (a6 : t.st = 0) {q : ℝ} (hq : (t.Qh : ℝ) ≤ q) :
    t.bound t.core ≤ idleAt q := by
  obtain ⟨c0, c1⟩ := core_idle h a5 a6
  obtain ⟨η1, small, -⟩ := smallTerms t h
  have η0 : 0 ≤ t.η := (exp_pos _).le
  have η2 := η1.le
  obtain ⟨-, hh, -, -, hr, -, hP, -⟩ := h
  have hr' : (t.Qrun : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have hh' : (t.hmax : ℝ) ≤ 7 := by exact_mod_cast hh
  have hc : (t.m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans_eq (by decide)
  have q0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq
  have tail : (t.Qa : ℝ) * (1 / (t.P : ℝ) ^ 4 + t.T * bits 169.9) ≤ 1 / 2 ^ 90 := by
    have := mid_nonneg t; have := post_nonneg t
    have e : bits 90 = 1 / 2 ^ 90 := bits_lit 90
    linarith
  have b1 := bits_191_9
  have b2 := bits_130_7
  have p1 := (bits_pos 191.9).le
  have p2 := (bits_pos 130.7).le
  have p3 := (bits_pos 169.9).le
  have pre1 : t.pre ≤ 1 / 2 ^ 218 + (7 + 1) * q * (1 / 2 ^ 256) + (q * (0.536 / 2 ^ 191) + 2 * q ^ 2 * (1 / 2 ^ 384)) +
      2 ^ 64 * (2 / ((240 * 8380417 * 2 ^ 13 + 1 : ℕ) : ℝ) ^ 3 + 1 / 2 ^ 169) + 1 / 2 ^ 90 := by
    unfold pre
    refine add_le_add ?_ tail
    unfold εA ε₁ εP
    rw [hP, bits_lit 218, bits_lit 256, bits_lit 384, bits_lit 169]
    gcongr
  have pre0 : 0 ≤ t.pre := by
    unfold pre εA ε₁ εP
    rw [bits_lit 218, bits_lit 256, bits_lit 384, bits_lit 169]
    positivity
  unfold bound mpc once chan pair trap eng run idleAt
  rw [a1, a2, a3, a4, bits_lit 513, bits_lit 256, bits_lit 512, bits_lit 508, bits_lit 249, bits_lit 293, bits_lit 300,
    bits_lit 248]
  simp only [mul_zero, zero_add]
  gcongr

theorem noAdvantage : NoAdvantage := by
  intro t h hm R0 R1 a1 a2 a3 a4 a5 a6
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · refine (bound_idle h hm R0 R1 a1 a2 a3 a4 a5 a6 (q := 2 ^ 128) (by exact_mod_cast hq)).trans ?_
    rw [bits_lit, idleAt]; norm_num
  · refine (bound_idle h hm R0 R1 a1 a2 a3 a4 a5 a6 (q := 2 ^ 64) (by exact_mod_cast hq)).trans
      (le_trans ?_ le_bits_65_5)
    rw [idleAt]; norm_num

end Glaze.Proof
