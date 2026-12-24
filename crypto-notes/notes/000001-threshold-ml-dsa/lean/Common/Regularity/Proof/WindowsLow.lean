import Common.Regularity.Proof.WindowsPower
/-! # Low powers of the envelopes of windows -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset Real _root_.Common.Regularity.Num

theorem power_le_poly {psi f : Fq → ℝ} {m : ℕ} {k4 k2 k1 k0 p4 p2 p1 : ℝ} (h4 : 0 ≤ k4) (h2 : 0 ≤ k2) (h1 : 0 ≤ k1)
    (h : ∀ x, psi x ^ m ≤ k4 * f x ^ 4 + k2 * f x ^ 2 + k1 * f x + k0) (e4 : power f 4 ≤ p4) (e2 : power f 2 ≤ p2)
    (e1 : power f 1 ≤ p1) : power psi m ≤ k4 * p4 + k2 * p2 + k1 * p1 + k0 * 8380417 := by
  refine (sum_le_sum fun x _ => h x).trans ?_
  simp only [power, pow_one] at e4 e2 e1
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [eq, mul_comm _ k0]
  gcongr

theorem cube_le {a c y z : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1) (_c0 : 0 ≤ c) (z0 : 0 ≤ z)
    (h : z ≤ a * y + c) : z ^ 3 ≤ 0 * y ^ 4 + (a ^ 3 + 3 * a ^ 2 * c) * y ^ 2 + 3 * c ^ 2 * y + c ^ 3 := by
  have e1 : a ^ 3 * y ^ 3 ≤ a ^ 3 * y ^ 2 := by gcongr ?_ * ?_; exact pow_le_pow_of_le_one y0 y1 (by norm_num)
  have e2 : 3 * c ^ 2 * y * a ≤ 3 * c ^ 2 * y := mul_le_of_le_one_right (by positivity) a1
  calc z ^ 3 ≤ (a * y + c) ^ 3 := by gcongr
    _ ≤ _ := by nlinarith

theorem fourth_le {a c y z : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1) (c0 : 0 ≤ c) (z0 : 0 ≤ z)
    (h : z ≤ a * y + c) :
    z ^ 4 ≤ a ^ 4 * y ^ 4 + (4 * a ^ 3 * c + 6 * c ^ 2) * y ^ 2 + 4 * c ^ 3 * y + c ^ 4 := by
  have e1 : 4 * a ^ 3 * c * y ^ 3 ≤ 4 * a ^ 3 * c * y ^ 2 := by
    gcongr ?_ * ?_; exact pow_le_pow_of_le_one y0 y1 (by norm_num)
  have e2 : 6 * c ^ 2 * y ^ 2 * a ^ 2 ≤ 6 * c ^ 2 * y ^ 2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ a0 a1)
  have e3 : 4 * c ^ 3 * y * a ≤ 4 * c ^ 3 * y := mul_le_of_le_one_right (by positivity) a1
  calc z ^ 4 ≤ (a * y + c) ^ 4 := by gcongr
    _ ≤ _ := by nlinarith

theorem lift_powers {f : Fq → ℝ} (hf : Shape f) {t p4 p2 : ℝ} (t0 : 0 ≤ t) (e4 : power f 4 ≤ p4) (e2 : power f 2 ≤ p2) :
    power (lift t f) 1 ≤ p2 + t * 8380417 ∧ power (lift t f) 2 ≤ p4 + 2 * t * p2 + t ^ 2 * 8380417 ∧
      power (lift t f) 3 ≤ (1 + 3 * t) * p4 + 3 * t ^ 2 * p2 + t ^ 3 * 8380417 := by
  have l0 (x : Fq) := ((shape_lift t0 hf).2 x).1
  have l1 := lift_le t0 f
  refine ⟨(power_le_poly (k4 := 0) (k2 := 1) (k1 := 0) (k0 := t) le_rfl zero_le_one le_rfl (fun x => ?_) e4 e2
      le_rfl).trans_eq (by ring),
    (power_le_poly (k4 := 1) (k2 := 2 * t) (k1 := 0) (k0 := t ^ 2) zero_le_one (by positivity) le_rfl (fun x => ?_) e4 e2
      le_rfl).trans_eq (by ring),
    (power_le_poly (k4 := 1 + 3 * t) (k2 := 3 * t ^ 2) (k1 := 0) (k0 := t ^ 3) (by positivity) (by positivity) le_rfl
      (fun x => ?_) e4 e2 le_rfl).trans_eq (by ring)⟩
  · linarith [l1 x]
  · exact (pow_le_pow_left₀ (l0 x) (l1 x) 2).trans_eq (by ring)
  · have := pow_le_pow_of_le_one (hf.2 x).1 (hf.2 x).2 (show 4 ≤ 6 by norm_num)
    refine (pow_le_pow_left₀ (l0 x) (l1 x) 3).trans ?_
    nlinarith

variable (D : Dirichlet)
include D

theorem power_one {W : ℕ} (W0 : 0 < W) (W1 : 2 * W ≤ q) : power (dir W) 1 ≤ 1 + 2 * (8380417 / (2 * W) * 17) := by
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  let phi : ℕ → ℝ := fun n => if n = 0 then 1 else 8380417 / (2 * W) / n
  refine le_trans (sum_le_sum fun x _ => pow_le_pow_left₀ ((D W W0 W1).1.2 x).1 ?_ 1)
    (power_one_le (phi := phi) (c := 8380417 / (2 * W)) (by simp [phi])
      (fun n => by simp only [phi]; split_ifs <;> positivity) (by positivity)
      fun n hn => by simp only [phi, if_neg hn.ne', le_refl])
  simp only [phi]
  split_ifs with h
  · exact ((D W W0 W1).1.2 x).2
  · have n0 : (0 : ℝ) < x.valMinAbs.natAbs := by exact_mod_cast Nat.pos_of_ne_zero h
    have a := mul_le_sin (ang_nonneg x.valMinAbs.natAbs) (ang_le (ZMod.natAbs_valMinAbs_le x))
    refine (dir_le_recip D W0 W1 (fun e => h (by simp [e])) (b := 2 * x.valMinAbs.natAbs / 8380417) (by positivity)
      (le_trans (le_of_eq ?_) a)).trans_eq (by field_simp)
    unfold ang
    field_simp

theorem sumsG : power (dir 32768) 4 ≤ 170.501 ∧ power (dir 32768) 2 ≤ 255.751 ∧ power (dir 32768) 1 ≤ 4349 := by
  obtain ⟨-, a, b, -⟩ := D 32768 (by norm_num) (by norm_num [q])
  exact ⟨b.trans_le (by norm_num [q]), a.trans_le (by norm_num [q]),
    (power_one D (by norm_num) (by norm_num [q])).trans (by norm_num)⟩

theorem sumsF : power (dir 8192) 4 ≤ 682.001 ∧ power (dir 8192) 2 ≤ 1023.001 ∧ power (dir 8192) 1 ≤ 17393 := by
  obtain ⟨-, a, b, -⟩ := D 8192 (by norm_num) (by norm_num [q])
  exact ⟨b.trans_le (by norm_num [q]), a.trans_le (by norm_num [q]),
    (power_one D (by norm_num) (by norm_num [q])).trans (by norm_num)⟩

theorem low_powers : (power gz 4 ≤ 190 ∧ power gz 3 ≤ 535) ∧ power fr 4 ≤ 736 ∧ power fr 3 ≤ 1350 := by
  have c := chi_range
  have g (x : Fq) : gz x ≤ 0.96835 * dir 32768 x + 0.03166 := by unfold gz mix; nlinarith [(shapeG D).2 x]
  have f (x : Fq) : fr x ≤ 0.96796 * dir 8192 x + 0.03205 := by unfold fr mix; nlinarith [(shapeF D).2 x]
  obtain ⟨g4, g2, g1⟩ := sumsG D
  obtain ⟨f4, f2, f1⟩ := sumsF D
  have G := (shapeG D).2
  have F := (shapeF D).2
  refine ⟨⟨(power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => fourth_le (G x).1 (G x).2 (by norm_num)
      (by norm_num) (by norm_num) ((shape_gz D).2 x).1 (g x)) g4 g2 g1).trans (by norm_num),
    (power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => cube_le (G x).1 (G x).2 (by norm_num)
      (by norm_num) (by norm_num) ((shape_gz D).2 x).1 (g x)) g4 g2 g1).trans (by norm_num)⟩,
    (power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => fourth_le (F x).1 (F x).2 (by norm_num)
      (by norm_num) (by norm_num) ((shape_fr D).2 x).1 (f x)) f4 f2 f1).trans (by norm_num),
    (power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => cube_le (F x).1 (F x).2 (by norm_num)
      (by norm_num) (by norm_num) ((shape_fr D).2 x).1 (f x)) f4 f2 f1).trans (by norm_num)⟩

theorem spread_powers {G : Fq → ℝ} (h : Spread 32768 (8 * 32767 / q) G) :
    power G 1 ≤ 255.751 ∧ power G 2 ≤ 186.51 ∧ power G 3 ≤ 186.51 := by
  obtain ⟨hs, h1, h2⟩ := h
  have e1 : power G 1 ≤ 255.751 := h1.trans (by norm_num [q])
  obtain ⟨g4, g2, -⟩ := sumsG D
  have le (x : Fq) : G x ≤ dir 32768 x ^ 2 + 0.03128 := by
    have := h2 x
    have c : (8 * 32767 / q : ℝ) ≤ 0.03128 := by norm_num [q]
    have c0 : (0 : ℝ) ≤ 8 * 32767 / q := by positivity
    unfold mix at this
    nlinarith [sq_nonneg (dir 32768 x)]
  have e2 : power G 2 ≤ 186.51 := by
    have pt (x : Fq) : G x ^ 2 ≤ dir 32768 x ^ 4 + 0.03128 * dir 32768 x ^ 2 + 0.03128 * G x := by
      nlinarith [le x, (hs.2 x).1, sq_nonneg (dir 32768 x), mul_le_mul_of_nonneg_left (le x) (hs.2 x).1,
        mul_le_mul_of_nonneg_left (le x) (sq_nonneg (dir 32768 x))]
    refine (sum_le_sum fun x _ => pt x).trans ?_
    simp only [power, pow_one] at e1 g4 g2
    simp only [sum_add_distrib, ← mul_sum]
    linarith
  exact ⟨e1, e2, (power_anti hs (by norm_num)).trans e2⟩

end Common.Regularity.Windows
