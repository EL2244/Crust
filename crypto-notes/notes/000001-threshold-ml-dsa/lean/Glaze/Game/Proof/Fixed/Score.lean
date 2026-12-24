import Glaze.Game.Proof.Fixed.Plan
import Glaze.Game.Proof.Fixed.NormalTail
import Glaze.Proof.Moment
import JointTest.Proof.NonceRound
/-! # The score and its dither in fixed point

The rounded sum has the masses of cells of a normal value, whose ends move by the errors. These masses are near those of the discrete
Gaussian around the computed score, to second order. -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Common.Gauss Set
open scoped ENNReal

/-- A ratio within `1 ± δ` off a rare set, and below `1 + δ` on it. -/
theorem renyi_second {β : Type} (p q : PMF β) (G : β → Prop) {b δ ε : ℝ} (hb : 1 < b) (δ0 : 0 ≤ δ) (bδ : b * δ ≤ 1 / 1000) (ε0 : 0 ≤ ε)
    (up : ∀ x, (p x).toReal ≤ (1 + δ) * (q x).toReal) (lo : ∀ x, G x → (1 - δ) * (q x).toReal ≤ (p x).toReal)
    (tail : mean q (fun x => ind ¬ G x) ≤ .ofReal ε) : renyi b p q ≤ .ofReal (1 + 0.501 * (b * δ) ^ 2 + b * ε) := by
  set C := 0.501 * (b * δ) ^ 2 with hC
  have C0 : 0 ≤ C := by positivity
  have b0 : 0 < b := by linarith
  have point (x : β) : p x ^ b * q x ^ (1 - b) + .ofReal b * q x ≤
      .ofReal b * p x + (.ofReal (1 + C) * q x + .ofReal b * (q x * ind ¬ G x)) := by
    have a := up x
    have l := lo x
    by_cases z : q x = 0
    · have : p x = 0 := by
        rw [z, ENNReal.toReal_zero, mul_zero] at a
        exact ((ENNReal.toReal_eq_zero_iff _).1 (a.antisymm ENNReal.toReal_nonneg)).resolve_right (p.apply_ne_top x)
      simp [z, this, b0]
    obtain ⟨P, P0, eP⟩ : ∃ P : ℝ, 0 ≤ P ∧ p x = .ofReal P := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm⟩
    obtain ⟨Q, Q0, eQ⟩ : ∃ Q : ℝ, 0 < Q ∧ q x = .ofReal Q :=
      ⟨_, ENNReal.toReal_pos z (q.apply_ne_top x), (ENNReal.ofReal_toReal (q.apply_ne_top x)).symm⟩
    obtain ⟨i, i0, ei, hi⟩ : ∃ i : ℝ, 0 ≤ i ∧ ind (¬ G x) = .ofReal i ∧ (G x ∨ i = 1) := by
      by_cases g : G x
      exacts [⟨0, le_rfl, by simp [ind, g], .inl g⟩, ⟨1, zero_le_one, by simp [ind, g], .inr rfl⟩]
    rw [eP, eQ, ENNReal.toReal_ofReal P0, ENNReal.toReal_ofReal Q0.le] at a l
    rw [eP, eQ, ei, ENNReal.ofReal_rpow_of_nonneg P0 b0.le, ENNReal.ofReal_rpow_of_pos Q0]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, rfl⟩ : ∃ t, P = t * Q := ⟨P / Q, by field_simp⟩
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left P0 Q0
    have t1 : t ≤ 1 + δ := le_of_mul_le_mul_right a Q0
    have near (h : 1 - δ ≤ t) : t ^ b ≤ 1 + b * (t - 1) + C := by
      have s : |b * (t - 1)| ≤ b * δ := by
        rw [abs_mul, abs_of_pos b0]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) b0.le
      have v : t ^ b ≤ exp (b * (t - 1)) := by
        rw [mul_comm, exp_mul]; exact rpow_le_rpow t0 (by linarith [add_one_le_exp (t - 1)]) b0.le
      have w : (b * (t - 1)) ^ 2 ≤ (b * δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) s 2
      linarith [Glaze.Proof.exp_le_quadratic (s.trans bδ)]
    have f : t ^ b + b ≤ b * t + (1 + C) + b * i := by
      have := mul_nonneg b0.le i0
      rcases hi with g | rfl
      · linarith [near (le_of_mul_le_mul_right (l g) Q0)]
      · rcases le_total t 1 with c | c
        · linarith [rpow_le_one t0 c b0.le, mul_nonneg b0.le t0]
        · linarith [near (by linarith)]
    rw [mul_rpow t0 Q0.le, mul_assoc, ← rpow_add Q0, add_sub_cancel, rpow_one]
    linarith [mul_le_mul_of_nonneg_right f Q0.le]
  have s := ENNReal.tsum_le_tsum point
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one, mul_one, add_comm (ENNReal.ofReal b), ← renyi_eq_sum] at s
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul b0.le]
  exact ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 s).trans (add_le_add_right (mul_le_mul_right tail _) _)

theorem normal_far : (gaussianReal 0 1).real {z | 11.19 ≤ |z|} ≤ 0.9 * 2⁻¹ ^ 93 := by
  have a : exp (-11.19 ^ 2 / 2) ≤ (2.7182818283 ^ 62)⁻¹ := by
    refine (exp_le_exp.2 (show _ ≤ -((62 : ℕ) : ℝ) by norm_num)).trans ?_
    rw [exp_neg, ← exp_one_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  refine (mills_abs (by norm_num)).trans (le_trans (b := 2 * ((2.7182818283 ^ 62)⁻¹ / 11.19 / 2.5066)) ?_ (by norm_num))
  gcongr; exact root_two_pi.1

/-- The deviation `σ` of the dither in units, and the width `s` of the exact dither. -/
structure Widths (σ s : ℝ) : Prop where
  lo : 0.541 * 2 ^ 26 ≤ σ
  hi : σ ≤ 0.54102 * 2 ^ 26
  pos : 0 < s
  sq : s ^ 2 = σ ^ 2 + 1 / 12
/-- The largest move of the end of a cell. -/
def slide : ℝ := 0.6036 * 2⁻¹ ^ 52
theorem slide_pos : 0 < slide := by unfold slide; positivity
variable {σ s : ℝ}

theorem Widths.facts (w : Widths σ s) : 0 < σ ∧ σ ≤ s ∧ s ≤ σ * (1 + 0.15 * 2⁻¹ ^ 52) ∧ ∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ a ≤ 3.4167 * 2⁻¹ ^ 52 ∧
    a - b ≤ 2⁻¹ ^ 100 ∧ (∀ k, (k / σ) ^ 2 = k ^ 2 * a) ∧ ∀ y, rho s (σ * y) = exp (-y ^ 2 / 2 + y ^ 2 * b / 24) := by
  have p : 0 < σ := lt_of_lt_of_le (by norm_num) w.lo
  have s0 := w.pos
  have sq : (0.541 * 2 ^ 26) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by norm_num) w.lo 2
  have le : σ ≤ s := le_of_sq_le_sq (by linarith [w.sq]) s0.le
  have a1 : (σ ^ 2)⁻¹ ≤ 3.4167 * 2⁻¹ ^ 52 := (inv_anti₀ (by norm_num) sq).trans (by norm_num)
  have ba : (s ^ 2)⁻¹ ≤ (σ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith [w.sq])
  refine ⟨p, le, le_of_sq_le_sq ?_ (by positivity), _, _, by positivity, ba, a1, ?_, fun k => by rw [div_pow, div_eq_mul_inv], fun y => ?_⟩
  · rw [w.sq, mul_pow]
    nlinarith [show (1 : ℝ) + 0.3 * 2⁻¹ ^ 52 ≤ (1 + 0.15 * 2⁻¹ ^ 52) ^ 2 by norm_num]
  · have : (σ ^ 2)⁻¹ - (s ^ 2)⁻¹ = (σ ^ 2)⁻¹ * (s ^ 2)⁻¹ / 12 := by field_simp; linarith [w.sq]
    rw [this]
    exact (div_le_div_of_nonneg_right (mul_le_mul a1 (ba.trans a1) (by positivity) (by positivity)) (by norm_num)).trans (by norm_num)
  · rw [rho, mul_pow, show σ ^ 2 = s ^ 2 - 1 / 12 by linarith [w.sq]]
    congr 1; field_simp; ring

theorem Widths.cell_le (w : Widths σ s) {y : ℝ} (hy : |y| ≤ 12) :
    (gaussianReal 0 1).real (Icc (y - (1 / 2 + slide) / σ) (y + (1 / 2 + slide) / σ)) ≤ (1 + 1.4 * 2⁻¹ ^ 52) * phi1 s (σ * y) := by
  obtain ⟨p, -, up, a, b, b0, ba, a1, ab, ea, eb⟩ := w.facts
  have s0 := w.pos
  have := slide_pos
  have y2 : y ^ 2 ≤ 12 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have k : (1 / 2 + slide) ^ 2 * a ≤ b / 4 + 2⁻¹ ^ 98 := by
    have := mul_le_mul (show (1 / 2 + slide) ^ 2 - 1 / 4 ≤ 2⁻¹ ^ 52 by norm_num [slide]) a1 (by linarith) (by positivity)
    linarith [show (2⁻¹ : ℝ) ^ 52 * (3.4167 * 2⁻¹ ^ 52) + 2⁻¹ ^ 100 / 4 ≤ 2⁻¹ ^ 98 by norm_num]
  have e : exp (-y ^ 2 / 2 + (1 / 2 + slide) ^ 2 * a / 6 * y ^ 2) ≤ exp (-y ^ 2 / 2 + y ^ 2 * b / 24) * (1 + 2⁻¹ ^ 90) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Glaze.Proof.exp_le_quadratic (t := 2⁻¹ ^ 91) (by norm_num [abs_le])).trans
      (by norm_num)) (exp_pos _).le)
    rw [← exp_add]
    have := mul_le_mul_of_nonneg_right k (sq_nonneg y)
    exact exp_le_exp.2 (by nlinarith [show (2⁻¹ : ℝ) ^ 98 * 24 ≤ 2⁻¹ ^ 91 by norm_num, pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 98])
  refine (normal_cell_le y (by positivity)).trans ?_
  have g : 2 * (1 / 2 + slide) * (1 + 2⁻¹ ^ 90) / σ ≤ (1 + 1.4 * 2⁻¹ ^ 52) / s := by
    rw [div_le_div_iff₀ p s0]
    refine le_trans (mul_le_mul_of_nonneg_left up (by positivity)) ?_
    rw [mul_comm σ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [slide]) p.le
  rw [ea, phi1, eb]
  calc _ ≤ 2 * ((1 / 2 + slide) / σ) * (exp (-y ^ 2 / 2 + y ^ 2 * b / 24) * (1 + 2⁻¹ ^ 90)) / √(2 * π) := by gcongr
    _ = 2 * (1 / 2 + slide) * (1 + 2⁻¹ ^ 90) / σ * (exp (-y ^ 2 / 2 + y ^ 2 * b / 24) / √(2 * π)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by ring)

theorem Widths.le_cell (w : Widths σ s) {y : ℝ} (hy : |y| ≤ 12) :
    (1 - 1.6345 * 2⁻¹ ^ 52) * phi1 s (σ * y) ≤ (gaussianReal 0 1).real (Icc (y - (1 / 2 - slide) / σ) (y + (1 / 2 - slide) / σ)) := by
  obtain ⟨p, le, -, a, b, b0, ba, a1, ab, ea, eb⟩ := w.facts
  have s0 := w.pos
  have h0 : 0 ≤ 1 / 2 - slide := by norm_num [slide]
  have y2 : y ^ 2 ≤ 12 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  refine le_trans ?_ (le_normal_cell y (by positivity))
  rw [ea, phi1, eb, ← div_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set k := (1 / 2 - slide) ^ 2 * a with hk
  have k0 : 0 ≤ k := by have := b0.le.trans ba; positivity
  have k1 : k ≤ a / 4 := by
    have := mul_le_mul_of_nonneg_right (show (1 / 2 - slide) ^ 2 ≤ 1 / 4 by norm_num [slide]) (b0.le.trans ba)
    linarith [hk]
  have k2 : b / 4 - 2⁻¹ ^ 98 ≤ k := by
    have := mul_le_mul (show 1 / 4 - (1 / 2 - slide) ^ 2 ≤ 2⁻¹ ^ 52 by norm_num [slide]) a1 (by linarith) (by positivity)
    linarith [hk, show (2⁻¹ : ℝ) ^ 52 * (3.4167 * 2⁻¹ ^ 52) ≤ 2⁻¹ ^ 98 by norm_num]
  set A := y ^ 2 * b / 24 with hA
  have A0 : 0 ≤ A := by positivity
  have A1 : A ≤ 2⁻¹ ^ 47 := (div_le_div_of_nonneg_right (mul_le_mul y2 (ba.trans a1) b0.le (by norm_num)) (by norm_num)).trans (by norm_num)
  have A2 : A - 2⁻¹ ^ 93 ≤ k / 6 * y ^ 2 := by
    have := mul_le_mul_of_nonneg_right k2 (sq_nonneg y)
    nlinarith [hA, show (2⁻¹ : ℝ) ^ 98 * 24 ≤ 2⁻¹ ^ 93 by norm_num, pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 98]
  have e : exp (-y ^ 2 / 2 + A) * (1 - A - 3.4167 * 2⁻¹ ^ 52 / 8) ≤ exp (-y ^ 2 / 2 - k / 2) := by
    rw [show -y ^ 2 / 2 - k / 2 = -y ^ 2 / 2 + A + (-A - k / 2) by ring, exp_add _ (-A - k / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-A - k / 2)]) (exp_pos _).le
  have f : 1 - 0.4272 * 2⁻¹ ^ 52 ≤ (1 + (A - 2⁻¹ ^ 93)) * (1 - A - 3.4167 * 2⁻¹ ^ 52 / 8) := by
    have := mul_le_mul A1 A1 A0 (by positivity)
    norm_num at *
    nlinarith
  have g : (1 - 1.6345 * 2⁻¹ ^ 52) / s ≤ 2 * ((1 / 2 - slide) / σ) * (1 - 0.4272 * 2⁻¹ ^ 52) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div₀ (by norm_num [slide]) (by norm_num [slide]) p le
  have z : 0 ≤ 1 - A - 3.4167 * 2⁻¹ ^ 52 / 8 := by linarith [show (2⁻¹ : ℝ) ^ 47 + 3.4167 * 2⁻¹ ^ 52 / 8 ≤ 1 by norm_num]
  calc _ = (1 - 1.6345 * 2⁻¹ ^ 52) / s * exp (-y ^ 2 / 2 + A) := by ring
    _ ≤ 2 * ((1 / 2 - slide) / σ) * ((1 + k / 6 * y ^ 2) * (1 - A - 3.4167 * 2⁻¹ ^ 52 / 8)) * exp (-y ^ 2 / 2 + A) :=
      mul_le_mul_of_nonneg_right (g.trans (mul_le_mul_of_nonneg_left (f.trans (by gcongr)) (by positivity))) (exp_pos _).le
    _ = 2 * ((1 / 2 - slide) / σ) * (1 + k / 6 * y ^ 2) * (exp (-y ^ 2 / 2 + A) * (1 - A - 3.4167 * 2⁻¹ ^ 52 / 8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

theorem delta_small : 0 ≤ delta 3 ∧ delta 3 ≤ 2⁻¹ ^ 110 := ⟨delta_nonneg 3, delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
  (show (-255.2 : ℝ) ≤ -(110 : ℕ) by norm_num)).trans_eq (by rw [rpow_neg zero_le_two, rpow_natCast, inv_pow]))⟩

theorem gauss_near (hs : 3 ≤ s) (c : ℝ) (n : ℤ) : phi1 s (n - c) ≤ (1 + 2⁻¹ ^ 110) * (gauss s c n).toReal ∧
    (1 - 2⁻¹ ^ 110) * (gauss s c n).toReal ≤ phi1 s (n - c) := by
  have s0 : 0 < s := by linarith
  have t := theta_mem (a := 3) (by norm_num) hs c
  have t0 := theta_pos s0 c
  have r := rho_pos s (n - c)
  have d := delta_small
  have p : 0 < s * √(2 * π) := by positivity
  rw [gauss_apply_real s0.ne', phi1, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ p t0, div_le_div_iff₀ t0 p, mul_comm _ (rho ..),
    mul_comm _ (rho ..), mul_assoc, mul_assoc]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ r.le <;> nlinarith [t.1, t.2]

theorem Widths.tail (w : Widths σ s) (c : ℝ) : mean (gauss s c) (fun n => ind ¬ |n - c| ≤ 11.195 * σ) ≤ .ofReal (2⁻¹ ^ 93) := by
  obtain ⟨p, le, up, -⟩ := w.facts
  have s0 := w.pos
  have big : 10 ^ 6 ≤ σ := le_trans (by norm_num) w.lo
  let f (z : ℝ) : ℤ := round (c + s * z)
  have mf : Measurable f := by simp only [f, round_eq]; fun_prop
  have one (n : ℤ) : gauss s c n ≤ .ofReal 1.1 * (gaussianReal 0 1).map f {n} := by
    have sub : Icc ((n - c) / s - 0.49 / s) ((n - c) / s + 0.49 / s) ⊆ f ⁻¹' {n} := fun z hz => by
      rw [← sub_div, ← add_div, mem_Icc, div_le_iff₀ s0, le_div_iff₀ s0] at hz
      exact round_eq_iff.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have a := (le_normal_cell _ (by positivity)).trans (measureReal_mono (μ := gaussianReal 0 1) sub)
    have b := (gauss_near (s := s) (by linarith) c n).2
    have h : (0.49 / s) ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ s0]; linarith) 2
    have e : 0.98 * (0.99 * phi1 s (n - c)) ≤ 2 * (0.49 / s) * (1 + (0.49 / s) ^ 2 / 6 * ((n - c) / s) ^ 2) *
        exp (-((n - c) / s) ^ 2 / 2 - (0.49 / s) ^ 2 / 2) / √(2 * π) := by
      rw [phi1, rho, show -(n - c) ^ 2 / (2 * s ^ 2) = -((n - c) / s) ^ 2 / 2 by field_simp, sub_eq_add_neg (_ / 2), exp_add]
      calc _ = 2 * (0.49 / s) * 1 * (exp (-((n - c) / s) ^ 2 / 2) * 0.99) / √(2 * π) := by field_simp; norm_num
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · linarith [add_one_le_exp (-((0.49 / s) ^ 2 / 2))]
    rw [Measure.map_apply mf (measurableSet_singleton n), ← ofReal_measureReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss s c) n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (show (0.99 : ℝ) ≤ 1 - 2⁻¹ ^ 110 by norm_num) (ENNReal.toReal_nonneg (a := gauss s c n))
    linarith [ENNReal.toReal_nonneg (a := gauss s c n)]
  have sub : f ⁻¹' {n | ¬ |n - c| ≤ 11.195 * σ} ⊆ {z | 11.19 ≤ |z|} := fun z hz => by
    have a := abs_sub_round (c + s * z)
    have b := abs_sub_abs_le_abs_sub (f z - c) (s * z)
    rw [abs_mul, abs_of_pos s0, abs_sub_comm _ (s * z), show s * z - (f z - c) = c + s * z - f z by ring] at b
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 0.15 * 2⁻¹ ^ 52 ≤ 1.0001 by norm_num) p.le
    exact le_of_mul_le_mul_left (by linarith [not_le.1 hz]) s0
  calc _ ≤ ∑' n, .ofReal 1.1 * indicator {n : ℤ | ¬ |n - c| ≤ 11.195 * σ} (fun n => (gaussianReal 0 1).map f {n}) n :=
        ENNReal.tsum_le_tsum fun n => by
          by_cases h : |n - c| ≤ 11.195 * σ
          · simp [ind, h]
          · rw [indicator_of_mem h]; simpa only [ind_pos h, mul_one] using one n
    _ ≤ .ofReal 1.1 * .ofReal (0.9 * 2⁻¹ ^ 93) := by
        rw [ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
          Measure.map_apply mf MeasurableSet.of_discrete, ← ofReal_measureReal]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((measureReal_mono sub).trans normal_far)) _
    _ ≤ _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The words are the cells of a normal value. -/
theorem words_eq {W : ℝ → Word 192} (mW : Measurable W) (hW : ∀ x, gaussianReal 0 1 (W ⁻¹' {x}) = 2⁻¹ ^ 192) (S : Set (Word 192)) :
    (Common.unif (Word 192)).toOuterMeasure S = gaussianReal 0 1 (W ⁻¹' S) := by
  rw [← Measure.map_apply mW MeasurableSet.of_discrete, ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => congrArg (S.indicator · x) (funext fun x => ?_)
  rw [Measure.map_apply mW (measurableSet_singleton x), hW, unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- The rounded sum against the discrete Gaussian around the computed score. -/
theorem Widths.near (w : Widths σ s) (h : NormalCells) (c : ℝ) {sum : Word 192 → ℝ}
    (hs : ∀ v : Word 192, v.Kept → ∃ z, |z - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |sum v - (c + σ * z)| ≤ 2⁻¹ ^ 56) :
    renyi 32768 ((fun v => round (sum v)) <$> normalWord) (gauss s c) ≤ .ofReal (exp (2.81 * 2⁻¹ ^ 75)) := by
  obtain ⟨W, mW, hW, cell⟩ := h
  obtain ⟨p, le, -⟩ := w.facts
  have big : 10 ^ 6 ≤ σ := le_trans (by norm_num) w.lo
  have half : 1 / σ ≤ 0.001 := by rw [div_le_iff₀ p]; linarith
  have err (z : ℝ) (k : (W z).Kept) : |sum (W z) - (c + σ * z)| < slide := by
    obtain ⟨z', a, b⟩ := hs _ k
    have d := (abs_sub_le z' _ z).trans (add_le_add a ((cell z).1 k).1)
    have e : |c + σ * z' - (c + σ * z)| ≤ 0.54102 * 2 ^ 26 * (2⁻¹ ^ 78 + 2⁻¹ ^ 98) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos p]; exact mul_le_mul w.hi d (abs_nonneg _) (by norm_num)
    exact ((abs_sub_le _ _ _).trans (add_le_add b e)).trans_lt (by norm_num [slide])
  set K := (gaussianReal 0 1).real (W ⁻¹' {v | v.Kept}) with hK
  have K1 : K ≤ 1 := measureReal_le_one
  have K0 : 1 - 2⁻¹ ^ 93 ≤ K := by
    have a : (W ⁻¹' {v | v.Kept})ᶜ ⊆ {z | 11.19 ≤ |z|} := fun z hz => by
      by_contra c; exact hz ((cell z).2 (by linarith [(not_le (a := 11.19) (b := |z|)).1 c]))
    have b := (measureReal_mono (μ := gaussianReal 0 1) a).trans normal_far
    rw [probReal_compl_eq_one_sub (mW MeasurableSet.of_discrete)] at b
    linarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 93]
  have mass (n : ℤ) : K * (((fun v => round (sum v)) <$> normalWord) n).toReal =
      (gaussianReal 0 1).real (W ⁻¹' {v | v.Kept ∧ round (sum v) = n}) := by
    have := mul_mean_given (Common.unif (Word 192)) Word.Kept fun v => ind (round (sum v) = n)
    rw [hK, measureReal_def, measureReal_def, ← words_eq mW hW, ← words_eq mW hW, ← ENNReal.toReal_mul, ← mean_ind_eq, mean_map',
      normalWord, this, ← mean_ind]
    congr 2; funext v
    by_cases k : v.Kept <;> simp [k]
  have y (n : ℤ) : σ * ((n - c) / σ) = n - c := mul_div_cancel₀ _ p.ne'
  refine (renyi_second _ _ (fun n : ℤ => |n - c| ≤ 11.195 * σ) (b := 32768) (δ := 1.635 * 2⁻¹ ^ 52) (ε := 2⁻¹ ^ 93)
    (by norm_num) (by positivity) (by norm_num) (by positivity) (fun n => ?_) (fun n hn => ?_) (w.tail c)).trans
    (ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (add_one_le_exp (2.81 * 2⁻¹ ^ 75))))
  all_goals
    have m := mass n
    have q := gauss_near (s := s) (by linarith) c n
    have q0 := ENNReal.toReal_nonneg (a := gauss s c n)
    have p0 := ENNReal.toReal_nonneg (a := ((fun v => round (sum v)) <$> normalWord) n)
  · have sub : W ⁻¹' {v | v.Kept ∧ round (sum v) = n} ⊆ Icc ((n - c) / σ - (1 / 2 + slide) / σ) ((n - c) / σ + (1 / 2 + slide) / σ) :=
      fun z hz => by
        have a := abs_lt.1 (err z hz.1)
        have b := round_eq_iff.1 hz.2
        rw [← sub_div, ← add_div, mem_Icc, div_le_iff₀ p, le_div_iff₀ p]
        constructor <;> linarith [a.1, a.2, b.1, b.2]
    have Kp : 0 < K := lt_of_lt_of_le (by norm_num) K0
    refine le_of_mul_le_mul_left (m.trans_le ?_) Kp
    rcases (W ⁻¹' {v | v.Kept ∧ round (sum v) = n}).eq_empty_or_nonempty with e | ⟨z, hz⟩
    · rw [e, measureReal_empty]; positivity
    have a := abs_le.1 ((cell z).1 hz.1).2
    have b := sub hz
    have d : (1 / 2 + slide) / σ ≤ 1 / σ := div_le_div_of_nonneg_right (by norm_num [slide]) p.le
    have e := (measureReal_mono sub).trans (w.cell_le (abs_le.2 ⟨by linarith [b.2], by linarith [b.1]⟩))
    rw [y] at e
    refine e.trans ((mul_le_mul_of_nonneg_left q.1 (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right K0 (by positivity))))
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) q0
  · have a : |(n - c) / σ| ≤ 11.195 := by rwa [abs_div, abs_of_pos p, div_le_iff₀ p]
    have d : (1 / 2 - slide) / σ ≤ 1 / σ := div_le_div_of_nonneg_right (by norm_num [slide]) p.le
    have sub : Icc ((n - c) / σ - (1 / 2 - slide) / σ) ((n - c) / σ + (1 / 2 - slide) / σ) ⊆ W ⁻¹' {v | v.Kept ∧ round (sum v) = n} :=
      fun z hz => by
        have k := (cell z).2 (abs_le.2 ⟨by linarith [hz.1, (abs_le.1 a).1], by linarith [hz.2, (abs_le.1 a).2]⟩)
        have b := abs_lt.1 (err z k)
        rw [← sub_div, ← add_div, mem_Icc, div_le_iff₀ p, le_div_iff₀ p] at hz
        exact ⟨k, round_eq_iff.2 ⟨by linarith [hz.1, b.1], by linarith [hz.2, b.2]⟩⟩
    have e := (w.le_cell (a.trans (by norm_num))).trans (measureReal_mono (μ := gaussianReal 0 1) sub)
    rw [y, ← m] at e
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left q.2 (by norm_num)).trans (e.trans (mul_le_of_le_one_left p0 K1)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) q0

theorem widths : Widths (2⁻¹ ^ 14 / unit) (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) := by
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have u : 0 < unit := by unfold unit; positivity
  refine ⟨?_, ?_, by positivity, ?_⟩
  · rw [le_div_iff₀ u, unit]; linarith
  · rw [div_le_iff₀ u, unit]; linarith
  · rw [div_pow, div_pow, sq_sqrt (by positivity)]; field_simp

theorem scorePart_of (h : NormalCells) : ScorePart := fun θ θ' η sum hη _ hs => by
  have w := widths
  have u : 0 < unit := by unfold unit; positivity
  obtain ⟨p, le, -⟩ := w.facts
  have big : 3 ≤ √(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit := le_trans (le_trans (by norm_num) w.lo) le
  have a := w.near h ((θ' - 2⁻¹ ^ 29) / unit) (sum := sum) fun v hv => by
    obtain ⟨z, z1, z2⟩ := hs v hv
    exact ⟨z, z1, by convert z2 using 3; ring⟩
  have b := renyi_gauss_le (α := 3) (a := 32767) (by norm_num) big (by norm_num) ((θ' - 2⁻¹ ^ 29) / unit) ((θ - 2⁻¹ ^ 29) / unit)
  have e : ((θ' - 2⁻¹ ^ 29) / unit - (θ - 2⁻¹ ^ 29) / unit) ^ 2 / (2 * (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) ^ 2) ≤ 2 ^ 27 * η ^ 2 := by
    have t : (θ' - θ) ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hη 2
    calc _ ≤ (η ^ 2 / unit ^ 2) / (2 * (2⁻¹ ^ 14 / unit) ^ 2) := by
          rw [← sub_div, sub_sub_sub_cancel_right, div_pow (θ' - θ)]; gcongr
      _ = _ := by field_simp
  refine (JointTest.Proof.renyi_le_sqrt (by norm_num) _ _ _ fun x => (gauss_pos w.pos.ne' ((θ' - 2⁻¹ ^ 29) / unit) x).ne').trans ?_
  rw [show (2 * 16384 : ℝ) = 32768 by norm_num, show (32768 - 1 : ℝ) = 32767 by norm_num]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow a (by norm_num)) (ENNReal.rpow_le_rpow b (by norm_num))).trans ?_
  have d := delta_small
  have d3 : (2⁻¹ : ℝ) ^ 110 ≤ 1 / 4 := by norm_num
  have k : (1 + delta 3) / (1 - delta 3) ≤ exp (3 * 2⁻¹ ^ 110) :=
    le_trans (by rw [div_le_iff₀ (by linarith [d.2])]; nlinarith [d.1, d.2]) (add_one_le_exp _)
  have k0 : 0 ≤ (1 + delta 3) / (1 - delta 3) := div_nonneg (by linarith [d.1]) (by linarith [d.2])
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow k0 k (by norm_num)) (exp_pos _).le) (exp_pos _).le) (by norm_num)).trans ?_)
  rw [← exp_mul, ← exp_add, ← exp_add, ← exp_mul, mul_div_assoc]
  have r : 1.414 * 2⁻¹ ^ 89 ≤ (2 : ℝ) ^ (-88.5 : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, show (-88.5 : ℝ) * (2 : ℕ) = -(177 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  refine exp_le_exp.2 ?_
  have : (2.81 * 2⁻¹ ^ 75 + 3 * (2⁻¹ : ℝ) ^ 110 * 32767) / 2 ≤ 16383 * (1.414 * 2⁻¹ ^ 89) := by norm_num
  nlinarith [sq_nonneg η]

end Glaze.Game.Fixed
