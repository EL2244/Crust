import Common.Regularity.Proof.Windows
import Common.Regularity.Proof.FineEnv
/-! # Envelopes for the character sum of a window

Near the frequency 0 the modulus falls like a parabola, since sin u is 8 sin(u/8) times three cosines. Further out it is
at most the inverse of W sin(π n / q). -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset Real _root_.Common.Regularity.Num

theorem cos_le_quartic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
  have h := cos_bound (x := x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  linarith [(abs_le.1 h).2]

theorem abs_sin_le_quartic {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : |sin u| ≤ u * (1 - 0.164 * u ^ 2 + 0.0087 * u ^ 4) := by
  have e : sin u = 8 * sin (u / 8) * (cos (u / 8) * cos (u / 4) * cos (u / 2)) := by
    have a := sin_two_mul (u / 2)
    have b := sin_two_mul (u / 4)
    have c := sin_two_mul (u / 8)
    rw [show 2 * (u / 2) = u by ring] at a
    rw [show 2 * (u / 4) = u / 2 by ring] at b
    rw [show 2 * (u / 8) = u / 4 by ring] at c
    rw [a, b, c]
    ring
  have p (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) : 0 ≤ cos x := (cos_pos_of_le_one (by rwa [abs_of_nonneg x0])).le
  have c8 := cos_le_quartic (x := u / 8) (by linarith) (by linarith)
  have c4 := cos_le_quartic (x := u / 4) (by linarith) (by linarith)
  have c2 := cos_le_quartic (x := u / 2) (by linarith) (by linarith)
  have p8 := p (u / 8) (by linarith) (by linarith)
  have p4 := p (u / 4) (by linarith) (by linarith)
  have p2 := p (u / 2) (by linarith) (by linarith)
  have s0 : 0 ≤ sin (u / 8) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
  have s1 : sin (u / 8) ≤ u / 8 := sin_le (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = u ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y4 : y ≤ 4 := by rw [hy]; nlinarith
  have u4 : u ^ 4 = y ^ 2 := by rw [hy]; ring
  have d8 : cos (u / 8) ≤ 1 - y / 128 + y ^ 2 * (5 / 393216) := c8.trans_eq (by rw [hy]; ring)
  have d4 : cos (u / 4) ≤ 1 - y / 32 + y ^ 2 * (5 / 24576) := c4.trans_eq (by rw [hy]; ring)
  have d2 : cos (u / 2) ≤ 1 - y / 8 + y ^ 2 * (5 / 1536) := c2.trans_eq (by rw [hy]; ring)
  have yy : y ^ 2 ≤ 4 * y := by nlinarith
  have m1 : cos (u / 8) * cos (u / 4) ≤ 1 - 0.039 * y + 0.00047 * y ^ 2 := by
    refine (mul_le_mul d8 d4 p4 (p8.trans d8)).trans ?_
    nlinarith [mul_nonneg y0 (sq_nonneg y), mul_nonneg (mul_nonneg y0 (sq_nonneg y)) (sub_nonneg.2 y4)]
  have m2 : cos (u / 8) * cos (u / 4) * cos (u / 2) ≤ 1 - 0.164 * y + 0.0087 * y ^ 2 := by
    refine (mul_le_mul m1 d2 p2 ((mul_nonneg p8 p4).trans m1)).trans ?_
    nlinarith [mul_nonneg y0 (sq_nonneg y), mul_nonneg (mul_nonneg y0 (sq_nonneg y)) (sub_nonneg.2 y4)]
  have m0 := mul_nonneg (mul_nonneg p8 p4) p2
  rw [e, abs_of_nonneg (by positivity), u4, ← hy]
  exact mul_le_mul (by linarith) m2 m0 h0

variable (D : Dirichlet) {W : ℕ} (W0 : 0 < W) (W1 : 2 * W ≤ q) {x : Fq}
include D W0 W1

theorem dir_le_recip (hx : x ≠ 0) {b : ℝ} (b0 : 0 < b) (hb : b ≤ sin (ang x.valMinAbs.natAbs)) : dir W x ≤ 1 / (W * b) := by
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  rw [(D W W0 W1).2.2.2 x hx]
  exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) (mul_le_mul_of_nonneg_left hb w.le)

/-- From a size r of at most 10,000 on, the modulus is at most q / (3.1415 W r). -/
theorem dir_le_beyond {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) (h : r ≤ x.valMinAbs.natAbs) :
    dir W x ≤ 8380417 / (3.1415 * W * r) := by
  have hx : x ≠ 0 := by rintro rfl; simp at h; omega
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have r1' : (r : ℝ) ≤ 10000 := by exact_mod_cast r1
  have h' : (r : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast h
  refine (dir_le_recip D W0 W1 hx (b := 3.1415 * r / 8380417) (by positivity) ?_).trans_eq (by field_simp)
  by_cases hn : x.valMinAbs.natAbs ≤ 16384
  · exact le_trans (by gcongr) (Fine.sin_ang_mid hn)
  · have n1 : (16384 : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast (by omega : 16384 ≤ x.valMinAbs.natAbs)
    have n2 : (x.valMinAbs.natAbs : ℝ) ≤ 4190208 := by exact_mod_cast ZMod.natAbs_valMinAbs_le x
    have a := mul_le_sin (ang_nonneg x.valMinAbs.natAbs) (show ang x.valMinAbs.natAbs ≤ π / 2 by
      unfold ang; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith [pi_pos])
    refine le_trans ?_ a
    unfold ang
    rw [show 2 / π * (π * (x.valMinAbs.natAbs : ℝ) / 8380417) = 2 * x.valMinAbs.natAbs / 8380417 by field_simp]
    gcongr ?_ / _
    linarith

/-- Near the frequency 0. -/
theorem dir_le_near (h : 3.1416 * W * x.valMinAbs.natAbs / 8380417 ≤ (2 : ℝ)) (hn : x.valMinAbs.natAbs ≤ 16384) :
    dir W x ≤ 1.00004 * (1 - 0.164 * (3.1415 * W * x.valMinAbs.natAbs / 8380417) ^ 2 +
      0.0087 * (3.1416 * W * x.valMinAbs.natAbs / 8380417) ^ 4) := by
  by_cases hx : x = 0
  · subst hx
    rw [(D W W0 W1).1.1]
    norm_num
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  have n0 : (0 : ℝ) < x.valMinAbs.natAbs := by
    exact_mod_cast Int.natAbs_pos.2 fun e => hx ((ZMod.valMinAbs_eq_zero x).1 e)
  have hs : 3.1415 * (x.valMinAbs.natAbs : ℝ) / 8380417 ≤ sin (π * x.valMinAbs.natAbs / q) := Fine.sin_ang_mid hn
  rw [(D W W0 W1).2.2.2 x hx]
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [eq] at hs ⊢
  have lo : 3.1415 * W * n / 8380417 ≤ π * W * n / 8380417 := by gcongr; linarith [pi_gt_d4]
  have hi : π * W * n / 8380417 ≤ 3.1416 * W * n / 8380417 := by gcongr; linarith [pi_lt_d4]
  have l0 : 0 < 3.1415 * W * n / 8380417 := by positivity
  have k : 3.1416 * W * n / 8380417 ≤ 1.00004 * (3.1415 * W * n / 8380417) := by
    have : 0 < W * n / 8380417 := by positivity
    nlinarith [show 3.1416 * W * n / 8380417 = 3.1416 * (W * n / 8380417 : ℝ) by ring,
      show 3.1415 * W * n / 8380417 = 3.1415 * (W * n / 8380417 : ℝ) by ring]
  have d : 3.1415 * W * n / 8380417 ≤ W * sin (π * n / 8380417) := by
    rw [show 3.1415 * W * n / 8380417 = W * (3.1415 * n / 8380417 : ℝ) by ring]
    gcongr
  have s := abs_sin_le_quartic (l0.le.trans lo) (hi.trans h)
  generalize π * W * n / 8380417 = u at *
  generalize 3.1415 * W * n / 8380417 = a at *
  generalize 3.1416 * W * n / 8380417 = b at *
  have u0 : 0 < u := l0.trans_le lo
  have e2 : a ^ 2 ≤ u ^ 2 := by gcongr
  have e4 : u ^ 4 ≤ b ^ 4 := by gcongr
  have u2 : u ^ 2 ≤ 4 := by nlinarith
  have pos : 0 ≤ 1 - 0.164 * u ^ 2 + 0.0087 * u ^ 4 := by nlinarith [pow_pos u0 4]
  rw [div_le_iff₀ (l0.trans_le d)]
  calc |sin u| ≤ (1.00004 * a) * (1 - 0.164 * a ^ 2 + 0.0087 * b ^ 4) :=
        s.trans (mul_le_mul (hi.trans k) (by linarith) pos (by positivity))
    _ = 1.00004 * (1 - 0.164 * a ^ 2 + 0.0087 * b ^ 4) * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left d (by nlinarith)

end Common.Regularity.Windows
