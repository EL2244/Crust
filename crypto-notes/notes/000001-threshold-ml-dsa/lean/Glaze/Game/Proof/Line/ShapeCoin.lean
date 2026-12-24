import Glaze.Game.Proof.Line.ShapeMass
/-! # The coin that keeps shifts and cosine -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Shape
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal

theorem short_near' (n : ℕ) {b : ℤ} {u : ℝ} (h : |b / 2 ^ (n + 640) - u| ≤ 2⁻¹ ^ (n + 640)) :
    |((b / 2 ^ n : ℤ) : ℝ) / 2 ^ 640 - u| ≤ 2⁻¹ ^ 639 := by
  have d := idiv b (2 ^ n) (by positivity)
  have p : (2⁻¹ : ℝ) ^ (n + 640) ≤ 2⁻¹ ^ 640 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  replace h := h.trans p
  rw [pow_add, ← div_div] at h
  rw [Int.cast_pow, Int.cast_ofNat] at d
  generalize (b : ℝ) / 2 ^ n = v at *
  generalize b / 2 ^ n = w at *
  rw [abs_le] at h ⊢
  constructor <;> linarith [d.1, d.2, h.1, h.2]
theorem short_near {b : ℤ} {u : ℝ} (h : Within (2⁻¹ ^ P) b u) : |(short b : ℝ) / 2 ^ 640 - u| ≤ 2⁻¹ ^ 639 :=
  short_near' (P - 640) (by rw [Nat.sub_add_cancel (by decide)]; exact h)

theorem cap_near {b : ℤ} {u : ℝ} (h : Within (2⁻¹ ^ P) b u) (hu : |u| ≤ 1) :
    cap b ≤ 2 ^ 640 ∧ |(cap b : ℝ) / 2 ^ 640 - (1 - u ^ 2) ^ 127| ≤ 2⁻¹ ^ 620 := by
  have s := short_near h
  have u2 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 hu
  have key : |((2 ^ 640 - (short b ^ 2 / 2 ^ 640).toNat : ℕ) : ℝ) / 2 ^ 640 - (1 - u ^ 2)| ≤ 2⁻¹ ^ 636 := by
    generalize short b = v at *
    have d := idiv (v ^ 2) (2 ^ 640) (by positivity)
    have e : (((v ^ 2 / 2 ^ 640).toNat : ℕ) : ℝ) = (v ^ 2 / 2 ^ 640 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))
    rw [← e, Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at d
    generalize (v ^ 2 / 2 ^ 640).toNat = w at *
    have q : |((v : ℝ) / 2 ^ 640) ^ 2 - u ^ 2| ≤ 2⁻¹ ^ 639 * 3 := by
      rw [sq_sub_sq, abs_mul, mul_comm]
      refine mul_le_mul s ?_ (abs_nonneg _) (by positivity)
      rw [abs_le] at s hu ⊢
      constructor <;> linarith [s.1, s.2, hu.1, hu.2]
    rw [div_pow, abs_le] at q
    rcases le_total w (2 ^ 640) with k | k
    · rw [Nat.cast_sub k, Cost.Leak.cast640, abs_le]
      constructor <;> linarith [d.1, d.2, q.1, q.2]
    · have : (2 : ℝ) ^ 640 ≤ w := by exact_mod_cast k
      rw [Nat.sub_eq_zero_of_le k, Nat.cast_zero, abs_le]
      constructor <;> linarith [d.1, d.2, q.1, q.2]
  have := power127_near (Nat.sub_le _ _) (sub_nonneg.2 u2) (by linarith [sq_nonneg u]) key
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem excess_lip {l h : ℝ} (l0 : 0 ≤ l) (lh : l ≤ h) (a b : ℝ) : |excess l h a - excess l h b| ≤ h * |a - b| := by
  have p := Qty.excess_add lh b (a - b); have q := Qty.excess_add lh a (b - a)
  have r := abs_le.1 (abs_excess_le (ξ := a - b) l0 lh); have s := abs_le.1 (abs_excess_le (ξ := b - a) l0 lh)
  rw [add_sub_cancel] at p q; rw [abs_sub_comm b a] at s
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem rise_near {x : Entry} {l : ℕ} {t : ℝ} (t0 : 0 ≤ t) (t4 : t ≤ 4) (hl : |(l : ℝ) / 2 ^ 640 - t| ≤ 2⁻¹ ^ 610)
    {b : (ZMod 32 × ZMod 32) × ℤ} {y : (ZMod 32 × ZMod 32) × ℝ} (e : b.1 = y.1) (h : Within (2⁻¹ ^ P) b.2 y.2) (hu : |y.2| ≤ 1) :
    |(rise x l b : ℝ) / 2 ^ 640 - t * gain x y| ≤ 2⁻¹ ^ 600 := by
  have s := short_near h
  have g := (gain_le (x := x) y).trans (mul_le_of_le_one_right (by norm_num) hu)
  have k := Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2)
  obtain ⟨e1, e2⟩ := Qty.tables _ k
  obtain ⟨a0, a1, a2⟩ := Qty.hi_le k
  simp only [rise, e, gain] at g ⊢
  generalize short b.2 = v at *
  generalize shell (x.j + y.1.1) (x.j' + y.1.2) = n at *
  have d := idiv (l * (highEnd n * max v 0 - lowEnd n * max (-v) 0)) (2 ^ 650) (by positivity)
  have c : ((l * (highEnd n * max v 0 - lowEnd n * max (-v) 0) : ℤ) : ℝ) / (2 ^ 650 : ℤ) =
      l * excess (Qty.lo n) (Qty.hi n) (v / 2 ^ 640) := by
    rw [div_eq_inv_mul (v : ℝ), Qty.excess_mul a1 (by positivity), excess, e1, e2, Qty.lo, Qty.hi]
    push_cast; ring
  rw [c] at d
  have p := (excess_lip a0 a1 (v / 2 ^ 640) y.2).trans (mul_le_mul a2 s (abs_nonneg _) (by norm_num))
  generalize excess (Qty.lo n) (Qty.hi n) (v / 2 ^ 640) = Y' at *
  generalize excess (Qty.lo n) (Qty.hi n) y.2 = Y at *
  generalize l * (highEnd n * max v 0 - lowEnd n * max (-v) 0) / 2 ^ 650 = r at *
  have q : |(l / 2 ^ 640 - t) * Y'| ≤ 2⁻¹ ^ 610 * 24 := by
    rw [abs_mul]
    refine mul_le_mul hl ?_ (abs_nonneg _) (by positivity)
    rw [abs_le] at p g ⊢
    constructor <;> linarith [p.1, p.2, g.1, g.2]
  have q' : |t * (Y' - Y)| ≤ 4 * (23.6 * 2⁻¹ ^ 639) := by
    rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul t4 p (abs_nonneg _) (by norm_num)
  rw [abs_le] at q q' ⊢
  constructor <;> linarith [d.1, d.2, q.1, q.2, q'.1, q'.2]

/-- A product at 640 places. -/
theorem mul_near {a b : ℕ} {x y e f M N : ℝ} (ha : |(a : ℝ) / 2 ^ 640 - x| ≤ e) (hb : |(b : ℝ) / 2 ^ 640 - y| ≤ f)
    (hM : (a : ℝ) / 2 ^ 640 ≤ M) (hN : |y| ≤ N) : |((a * b / 2 ^ 640 : ℕ) : ℝ) / 2 ^ 640 - x * y| ≤ e * N + M * f + 2⁻¹ ^ 640 := by
  have d := Cost.Leak.div_lower (a * b) (2 ^ 640) (by positivity)
  rw [Cost.Leak.cast640, Nat.cast_mul] at d
  have p : |(a / 2 ^ 640 - x) * y| ≤ e * N := by rw [abs_mul]; exact mul_le_mul ha hN (abs_nonneg _) ((abs_nonneg _).trans ha)
  have a0 : (0 : ℝ) ≤ a / 2 ^ 640 := by positivity
  have q : |a / 2 ^ 640 * (b / 2 ^ 640 - y)| ≤ M * f := by
    rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul hM hb (abs_nonneg _) (a0.trans hM)
  generalize a * b / 2 ^ 640 = w at *
  rw [abs_le] at p q ⊢
  constructor <;> linarith [d.1, d.2, p.1, p.2, q.1, q.2]
theorem expNeg_rise {r : ℤ} {w : ℝ} (hw : |w| ≤ 95) (h : |(r : ℝ) / 2 ^ 640 - w| ≤ 2⁻¹ ^ 600) :
    |(expNeg (96 * 2 ^ 640 - r).toNat : ℝ) / 2 ^ 640 - exp (-(96 - w))| ≤ 2⁻¹ ^ 599 := by
  have ⟨h1, h2⟩ := abs_le.1 h
  have ⟨w1, w2⟩ := abs_le.1 hw
  have c : ((96 * 2 ^ 640 - r : ℤ) : ℝ) = 96 * 2 ^ 640 - r := by rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]
  have p : 0 ≤ 96 * 2 ^ 640 - r := Int.cast_nonneg_iff.1 (show (0 : ℝ) ≤ _ by rw [c]; linarith)
  have e : (((96 * 2 ^ 640 - r).toNat : ℕ) : ℝ) = 96 * 2 ^ 640 - r := by rw [← c, ← Int.cast_natCast, Int.toNat_of_nonneg p]
  generalize (96 * 2 ^ 640 - r).toNat = n at *
  have le : n ≤ 2 ^ 650 := by
    have : (n : ℝ) ≤ 2 ^ 650 := by linarith
    exact_mod_cast this
  have a := abs_le.1 ((Cost.Leak.expNeg_near n).2 le)
  have b := Cost.Leak.exp_lip (a := n / 2 ^ 640) (b := 96 - w) (by positivity) (by linarith)
  have b := abs_le.1 (b.trans (show _ ≤ (2⁻¹ : ℝ) ^ 600 from abs_le.2 ⟨by linarith, by linarith⟩))
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem ratio_near {N E n D δ : ℝ} (D0 : 0 < D) (n0 : 0 ≤ n) (nD : n ≤ D) (hN : |N - n| ≤ δ * D) (hE : |E - D| ≤ δ * D) (hδ : δ ≤ 1 / 2) :
    0 < E ∧ |N / E - n / D| ≤ 4 * δ := by
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hN) D0
  have half : D / 2 ≤ E := by nlinarith [(abs_le.1 hE).1]
  have E0 : 0 < E := by linarith
  refine ⟨E0, ?_⟩
  rw [show N / E - n / D = ((N - n) - n / D * (E - D)) / E by field_simp; ring, abs_div, abs_of_pos E0, div_le_iff₀ E0]
  have : |n / D * (E - D)| ≤ 1 * (δ * D) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg n0 D0.le)]
    exact mul_le_mul ((div_le_one D0).2 nD) hE (abs_nonneg _) zero_le_one
  refine (abs_sub _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left half δ0]
theorem chance_near {a b : ℕ} {φ η : ℝ} (hb : 0 < b) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (h : |(a : ℝ) / b - φ| ≤ η) :
    chance a b true ≤ .ofReal φ + .ofReal η ∧ .ofReal φ ≤ chance a b true + .ofReal η := by
  have η0 := (abs_nonneg _).trans h
  have ⟨h1, h2⟩ := abs_le.1 h
  have e : (a : ℝ≥0∞) / b = .ofReal (a / b) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [chance_apply hb, e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ← ENNReal.ofReal_add φ0 η0,
    ← ENNReal.ofReal_add (le_min (by positivity) zero_le_one) η0]
  refine ⟨ENNReal.ofReal_le_ofReal ((min_le_left ..).trans (by linarith)), ENNReal.ofReal_le_ofReal ?_⟩
  rw [← sub_le_iff_le_add]
  exact le_min (by linarith) (by linarith)
theorem one_le_dens : 1 ≤ Qty.dens := by
  have : 2 ^ 128 * Nat.factorial 127 ≤ Nat.doubleFactorial 255 := by decide +kernel
  rw [Qty.dens, one_le_div (by positivity)]
  exact_mod_cast this

/-- The chance to keep. -/
def phi (t : ℝ) (x : Entry) (y : (ZMod 32 × ZMod 32) × ℝ) : ℝ := Qty.dens * (1 - y.2 ^ 2) ^ 127 * (exp (t * gain x y) / mgf t) / 2 ^ 19

theorem coin_near {x : Entry} {l : ℕ} {t : ℝ} (t0 : 0 ≤ t) (t4 : t ≤ 4) (hl : |(l : ℝ) / 2 ^ 640 - t| ≤ 2⁻¹ ^ 610) (le : l ≤ 2 ^ 642)
    {b : (ZMod 32 × ZMod 32) × ℤ} {y : (ZMod 32 × ZMod 32) × ℝ} (e : b.1 = y.1) (h : Within (2⁻¹ ^ P) b.2 y.2) (hu : |y.2| ≤ 1)
    (one : phi t x y ≤ 1) {q : ℝ≥0∞} (hq : q = chance (cap b.2 * expNeg (96 * 2 ^ 640 - rise x l b).toNat / 2 ^ 640)
      (massBy l * (fix 640 (2 ^ 19 * exp (-96) / Qty.dens)).toNat / 2 ^ 640) true) :
    q ≤ .ofReal (phi t x y) + .ofReal (2⁻¹ ^ 297) ∧ .ofReal (phi t x y) ≤ q + .ofReal (2⁻¹ ^ 297) := by
  have g := mul_le95 t0 t4 ((gain_le (x := x) y).trans (mul_le_of_le_one_right (by norm_num) hu))
  obtain ⟨c1, c2⟩ := cap_near h hu
  have c1 : (cap b.2 : ℝ) / 2 ^ 640 ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast c1) (by positivity)
  have N := mul_near c2 (expNeg_rise g (rise_near t0 t4 hl e h hu)) c1 (N := 1)
    (by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith [(abs_le.1 g).2]))
  have m := massBy_near le t0 t4 hl
  have m1 := one_le_mgf t0
  have m2 := mgf_le t0 t4
  have d1 := one_le_dens
  have d2 := Qty.dens_le
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 19 * exp (-96) / Qty.dens := ⟨_, rfl⟩
  have k0 : 2⁻¹ ^ 123 ≤ k := by
    have : (2 ^ 139)⁻¹ ≤ exp (-96) := by rw [exp_neg]; exact inv_anti₀ (exp_pos _) exp96
    rw [hk, le_div_iff₀ Qty.dens_pos]; linarith
  have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
  have f : |((fix 640 k).toNat : ℝ) / 2 ^ 640 - k| ≤ 2⁻¹ ^ 640 := by
    have := abs_le.1 (fix_toNat (k := 640) kp.le)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have E := mul_near m f (M := 2 ^ 140) (by linarith [(abs_le.1 m).2]) (abs_of_pos kp).le
  have D : k ≤ mgf t * k := le_mul_of_one_le_left kp.le m1
  have u2 : 0 ≤ (1 - y.2 ^ 2) ^ 127 := pow_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hu)) _
  have p : phi t x y = (1 - y.2 ^ 2) ^ 127 * exp (-(96 - t * gain x y)) / (mgf t * k) := by
    rw [phi, hk, neg_sub, sub_eq_add_neg (t * _), exp_add]
    have := exp_pos (-96)
    generalize (1 - y.2 ^ 2) ^ 127 = z
    field_simp
  have D0 : 0 < mgf t * k := by linarith
  have r := ratio_near (δ := 2⁻¹ ^ 299) D0 (mul_nonneg u2 (exp_pos _).le) ((div_le_one D0).1 (p ▸ one)) (N.trans (by linarith)) (E.trans (by linarith))
    (by norm_num)
  rw [div_div_div_cancel_right₀ (by positivity), ← p] at r
  rw [hq, ← hk]
  exact chance_near (Nat.cast_pos.1 ((div_pos_iff_of_pos_right (by positivity)).1 r.1)) (p ▸ div_nonneg (mul_nonneg u2 (exp_pos _).le) D0.le) one (r.2.trans (by norm_num))

end Glaze.Game.Line.Shape
