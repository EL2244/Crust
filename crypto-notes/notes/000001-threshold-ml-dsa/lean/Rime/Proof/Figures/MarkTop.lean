import Rime.Proof.Figures.MarkTotal
open Common
noncomputable section
namespace Rime.Constants
open Real Shared.Games
open scoped ENNReal

section
variable {p : PMF Pair} {k : Pair → ℤ → ℝ≥0∞} {u : Pair → ℝ} {φ μ ν s T y δ ε e : ℝ}
theorem mark_up (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε) (e0 : 0 ≤ e) (y0 : 0 ≤ y)
    (h : ∀ x (xi : ℤ), k x xi ≤ .ofReal (max (φ - exp (μ - u x - s * xi)) 0 + ε))
    (A : ∀ m, avg xiLaw (fun x => .ofReal (φ - exp (m - s * x))) ≤ .ofReal ((1 + δ) * put φ (m - ν) T))
    (J : avg p (fun x => .ofReal (put φ (μ - ν - u x) T)) ≤ .ofReal e * .ofReal y) :
    avg p (fun x => avg xiLaw (k x)) ≤ .ofReal ((1 + δ) * (e * y) + ε) := by
  calc _ ≤ avg p fun x => .ofReal (1 + δ) * .ofReal (put φ (μ - ν - u x) T) + .ofReal ε := mark_avg_mono _ fun x => by
        refine (mark_avg_mono (g := fun xi : ℤ => .ofReal (φ - exp (μ - u x - s * xi)) + .ofReal ε) _ fun xi => ?_).trans ?_
        · rw [← mark_ofReal_max]; exact (h x xi).trans ENNReal.ofReal_add_le
        · rw [mark_avg_add, mark_avg_const, ← ENNReal.ofReal_mul (by positivity), sub_right_comm μ ν]
          exact add_le_add (A _) le_rfl
    _ ≤ _ := by
        rw [mark_avg_add, mark_avg_const, mark_avg_mul, ENNReal.ofReal_add (by positivity) ε0, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul e0]
        exact add_le_add (mul_le_mul' le_rfl J) le_rfl
theorem mark_low (δ1 : δ ≤ 1) (h : ∀ x (xi : ℤ), .ofReal (φ - exp (μ - u x - s * xi)) ≤ k x xi)
    (A : ∀ m, .ofReal ((1 - δ) * put φ (m + ν + δ) T) ≤ avg xiLaw fun x => .ofReal (φ - exp (m - s * x)))
    (J : .ofReal y ≤ .ofReal e * avg p fun x => .ofReal (put φ (μ + ν + δ - u x) T)) :
    .ofReal ((1 - δ) * y) ≤ .ofReal e * avg p fun x => avg xiLaw (k x) := by
  rw [ENNReal.ofReal_mul (by linarith)]
  refine (mul_le_mul' le_rfl J).trans ?_
  rw [mul_left_comm, ← mark_avg_mul]
  refine mul_le_mul' le_rfl (mark_avg_mono _ fun x => ?_)
  rw [← ENNReal.ofReal_mul (by linarith), show μ + ν + δ - u x = μ - u x + ν + δ by ring]
  exact (A _).trans (mark_avg_mono _ (h x))
end

theorem mark_root_near {β B κ : ℝ} (β0 : 0 < β) (B0 : 0 ≤ B) (h : |B ^ 2 - β ^ 2| ≤ κ) (hκ : κ ≤ β ^ 2 / 100) :
    |B - β| ≤ κ / (1.99 * β) := by
  have h1 := (abs_le.1 h).1
  have h2 : 0.99 * β ≤ B := by
    by_contra c
    nlinarith [not_le.1 c]
  rw [le_div_iff₀ (by positivity)]
  calc |B - β| * (1.99 * β) ≤ |B - β| * (B + β) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |B ^ 2 - β ^ 2| := by rw [← abs_of_nonneg (show 0 ≤ B + β by positivity), ← abs_mul]; congr 1; ring
    _ ≤ κ := h

theorem shift_cost {φ β s w d B : ℝ} (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (β0 : 0 < β) (β8 : β ≤ 1 / 8) (β10 : 1 / 2 ^ 10 ≤ β ^ 2)
    (φβ : φ * β ≤ 45 / 1000) (s0 : 0 ≤ s) (sβ : 2 ^ 28 * s ≤ β) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2 ^ 64) (B0 : 0 ≤ B)
    (hd : |d| ≤ w + 2 * s ^ 2 + 1 / 2 ^ 100) (hB : |B ^ 2 - β ^ 2| ≤ 2 * β * w + 4 * s ^ 2) :
    φ * (|d| + 0.8 * |B - β|) ≤ 3 / 2 ^ 61 := by
  have s2 : s ^ 2 ≤ β ^ 2 / 2 ^ 56 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by positivity) sβ]
  have k : 2 * β * w + 4 * s ^ 2 ≤ β * (2 * w + β / 2 ^ 54) := by nlinarith
  have n := mark_root_near β0 B0 (hB.trans k) (by nlinarith)
  rw [show β * (2 * w + β / 2 ^ 54) / (1.99 * β) = (2 * w + β / 2 ^ 54) / 1.99 by field_simp] at n
  have a : |d| + 0.8 * |B - β| ≤ 2 * w + 1 / 2 ^ 100 + β * (0.93 / 2 ^ 55) := by
    have s3 : s ^ 2 ≤ β / 2 ^ 59 := s2.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    norm_num at n s3 hd ⊢; linarith
  calc φ * (|d| + 0.8 * |B - β|) ≤ φ * (2 * w + 1 / 2 ^ 100 + β * (0.93 / 2 ^ 55)) := mul_le_mul_of_nonneg_left a φ0
    _ = φ * (2 * w + 1 / 2 ^ 100) + φ * β * (0.93 / 2 ^ 55) := by ring
    _ ≤ 1 * (2 * (1 / 2 ^ 64) + 1 / 2 ^ 100) + 45 / 1000 * (0.93 / 2 ^ 55) :=
      add_le_add (mul_le_mul φ1 (by linarith) (by positivity) zero_le_one) (mul_le_mul_of_nonneg_right φβ (by positivity))
    _ ≤ _ := by norm_num

theorem mark_ec_near : ec ≤ 1 + 1 / 2 ^ 100 := by
  have e : eps = 1 / 2 ^ 110 := by unfold eps; norm_num
  unfold ec; rw [e]; norm_num

theorem mark_widths {ω b β D s w : ℝ} (hb : b + D ^ 2 = β ^ 2) (mark_slack : b + 1 / 2 ^ 59 ≤ (1 - ω ^ 2) * β ^ 2) (ω0 : 0 < ω)
    (ω1 : ω ^ 2 ≤ 1 / 50) (β0 : 0 < β) (β8 : β ≤ 1 / 8) (D0 : 0 ≤ D) (Dβ : D ≤ β) (s0 : 0 ≤ s) (w0 : 0 ≤ w)
    (w1 : w ≤ 1 / 2 ^ 64) (up : 2 ^ 28 * s ≤ D) (low : D - w ≤ 2 ^ 28 * s) (σ : ℝ) (hσ : σ = 4 ∨ σ = -4) :
    let T := s * √(2 ^ 56 + σ)
    0 < T ∧ ω ^ 2 * (b + T ^ 2) ≤ T ^ 2 ∧ |b + T ^ 2 - β ^ 2| ≤ 2 * β * w + 4 * s ^ 2 := by
  intro T
  have σ4 : |σ| = 4 := by rcases hσ with h | h <;> simp [h]
  have σ1 := (abs_le.1 σ4.le).1
  have σ2 := (abs_le.1 σ4.le).2
  have T2 : T ^ 2 = (2 ^ 28 * s) ^ 2 + σ * s ^ 2 := by
    simp only [T]; rw [mul_pow, sq_sqrt (by linarith [show (4 : ℝ) ≤ 2 ^ 56 by norm_num])]; ring
  have t0 : 0 ≤ 2 ^ 28 * s := by positivity
  have s2 : s ^ 2 ≤ 1 / 2 ^ 62 := by
    have : s ≤ 1 / 2 ^ 31 := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have c1 : -(4 * s ^ 2) ≤ σ * s ^ 2 := by nlinarith [sq_nonneg s]
  have c2 : σ * s ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg s]
  generalize 2 ^ 28 * s = t at *
  have q1 : t ^ 2 ≤ D ^ 2 := by nlinarith
  have q2 : D ^ 2 - 2 * β * w ≤ t ^ 2 := by nlinarith
  have βw : β * w ≤ 1 / 8 * (1 / 2 ^ 64) := mul_le_mul β8 w1 w0 (by norm_num)
  have lo : D ^ 2 - 1 / 2 ^ 59 ≤ T ^ 2 := by rw [T2]; norm_num at *; linarith
  have ωβ : 0 < ω ^ 2 * β ^ 2 := by positivity
  have T0 : 0 ≤ T := mul_nonneg s0 (sqrt_nonneg _)
  refine ⟨lt_of_le_of_ne T0 fun h => ?_, by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith [mul_nonneg β0.le w0]⟩⟩
  rw [← h] at lo; nlinarith

theorem final_arith {m d y y' δ ε e : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (d1 : d ≤ 1) (hδ : δ = 1 / 2 ^ 100) (hε : ε = 1 / 2 ^ 63)
    (e1 : 1 ≤ e) (e2 : e ≤ 1 + 1 / 2 ^ 100) (y0 : 0 ≤ y) (hy : |y - d| ≤ 3 / 2 ^ 61) (hy' : |y' - d| ≤ 3 / 2 ^ 61)
    (up : m ≤ (1 + δ) * (e * y) + ε) (low : (1 - δ) * y' ≤ e * m) : |m - d| ≤ 1 / 2 ^ 59 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  obtain ⟨b1, b2⟩ := abs_le.1 hy'
  subst hδ hε
  have y2 : y ≤ 2 := by norm_num at a2; linarith
  have y2' : y' ≤ 2 := by norm_num at b2; linarith
  have k1 : e * y ≤ y + 1 / 2 ^ 100 * 2 := by nlinarith
  have k2 : e * m ≤ m + 1 / 2 ^ 100 := by nlinarith
  have k3 : (1 + 1 / 2 ^ 100) * (e * y) ≤ (1 + 1 / 2 ^ 100) * (y + 1 / 2 ^ 100 * 2) := mul_le_mul_of_nonneg_left k1 (by positivity)
  rw [abs_le]; norm_num at *; constructor <;> linarith

theorem marks (hC : Counts) (hB : Between) (hP : Puts) (hJ : Joins) : Marks := by
  intro ℓ hℓ P hp A c N w hA hQ0 hQ
  obtain ⟨f, fl⟩ := places_fine ℓ hℓ P hp
  have hZ : (0 : ℝ) < P.Z := f.Z_pos
  obtain ⟨sl, lt⟩ := energy_lt hℓ hp hQ
  have S := scale_of hZ hQ0 lt
  have hφ := phi_pos fl
  have hb := bf_le f fl
  have φ1 : phi P ≤ 1 := by
    have t88 : (0 : ℝ) < 2 ^ (-88 : ℤ) := by positivity
    exact (lt_add_of_pos_right _ t88).le.trans ((le_mul_of_one_le_right (add_pos hφ t88).le f.one_lt_M.le).trans (phi_M f fl))
  have w0 : (0 : ℝ) ≤ 1 / (2 ^ 32 * P.Z) := by positivity
  have w1 : (1 : ℝ) / (2 ^ 32 * P.Z) ≤ 1 / 2 ^ 64 := by
    have : (2 : ℝ) ^ 32 ≤ P.Z := by exact_mod_cast fl.2.2.1
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [this])
  have s28 := (scale_facts S.s0 S.D0 S.DB hb.2 w0 S.up S.low).1
  have β10 : 1 / 2 ^ 10 ≤ bf P ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 (mark_slack ℓ hℓ P hp).2.1; push_cast at this; rw [bf_sq]; norm_num at this ⊢; exact this
  have φβ : phi P * bf P ≤ 45 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 (mark_slack ℓ hℓ P hp).2.2; push_cast at this
    refine (pow_le_pow_iff_left₀ (mul_pos hφ hb.1).le (by norm_num) two_ne_zero).1 ?_
    rw [mul_pow, bf_sq]; unfold phi; norm_num at this ⊢; exact this
  have bq : (ofPlace ℓ P).b (energy c N) ^ 2 = 2 * (energy c N : ℝ) / P.Z :=
    sq_sqrt (div_nonneg (mul_nonneg zero_le_two (by exact_mod_cast hQ0)) hZ.le)
  have hD : 2 * (energy c N : ℝ) / P.Z + √(2 * ((P.Qb - energy c N : ℤ) : ℝ) / P.Z) ^ 2 = bf P ^ 2 := by
    rw [S.sq, bf_sq]; push_cast; ring
  have W := mark_widths hD sl f.ω_pos f.ω_sq hb.1 hb.2 S.D0 S.DB S.s0 w0 w1 S.up S.low
  obtain ⟨u1, u2, u3⟩ := W 4 (.inl rfl)
  obtain ⟨l1, l2, l3⟩ := W (-4) (.inr rfl)
  rw [← sub_eq_add_neg] at l1 l2 l3
  rw [← bq] at u2 u3 l2 l3
  have hV : 1183 ^ 2 < (ofPlace ℓ P).V := by have := f.2.2.1; omega
  have hz : (ofPlace ℓ P).Z = 64 * (ofPlace ℓ P).V := rfl
  have C (x : Pair) := (hC ℓ hℓ P hp (2 * cross c N x + energy c N + P.lnMZ) (energy c N) hQ0 lt).1
  have X (x : Pair) : -((2 * cross c N x + energy c N + P.lnMZ + P.Qb - energy c N : ℤ) : ℝ) / P.Z =
      -bf P ^ 2 / 2 - P.lnMZ / P.Z - 2 * cross c N x / P.Z := by rw [bf_sq]; push_cast; ring
  have δv : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  have εv : (2 : ℝ) ^ (-63 : ℤ) = 1 / 2 ^ 63 := by norm_num
  have sβ := S.up.trans S.DB
  generalize ((2 ^ 65 * (P.Qb - energy c N) * P.Z : ℤ).toNat.sqrt : ℝ) / (2 ^ 60 * P.Z) = s at *
  have s2 := sq_nonneg s
  have y0 := fun μ T h => (hP (phi P) μ 0 T T hφ.le h h).2.2.1
  have near := fun μ T h => (hP (phi P) μ (-bf P ^ 2 / 2 - P.lnMZ / P.Z) T (bf P) hφ.le h hb.1.le).2.1
  have up := mark_up (p := onCoset A (wide 1 P.V 0) w) (u := fun x => 2 * cross c N x / P.Z)
    (μ := -bf P ^ 2 / 2 - P.lnMZ / P.Z - 1 / (2 ^ 32 * P.Z)) (by positivity) (by positivity : (0 : ℝ) ≤ 2 ^ (-63 : ℤ))
    (zero_le_one.trans one_le_ec) (y0 _ _ (sqrt_nonneg _))
    (fun x xi => mark_le_ofReal_of (((C x xi).2).trans (le_of_eq (by rw [X]; congr 4; ring))))
    (fun m => (hB s (phi P) m S.s0 s28 hφ.le).1) (hJ A (ofPlace ℓ P) c N w _ _ _ hA hz hV hφ.le u1 u2).1
  have low := mark_low (p := onCoset A (wide 1 P.V 0) w) (u := fun x => 2 * cross c N x / P.Z)
    (μ := -bf P ^ 2 / 2 - P.lnMZ / P.Z) (δv.le.trans (by norm_num))
    (fun x xi => mark_ofReal_le_of ((le_max_left _ _).trans ((le_of_eq (by rw [X])).trans (C x xi).1)))
    (fun m => (hB s (phi P) m S.s0 s28 hφ.le).2.2.1) (hJ A (ofPlace ℓ P) c N w _ _ _ hA hz hV hφ.le l1 l2).2
  have eq : ((onCoset A (wide 1 P.V 0) w).bind (verdictLaw P c N)) .mark = _ :=
    (mark_bind_avg ..).trans (congrArg _ (funext fun x => mark_verdictLaw_eq P c N x .mark))
  rw [← eq] at up low
  have fin := PMF.apply_ne_top ((onCoset A (wide 1 P.V 0) w).bind (verdictLaw P c N)) .mark
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (zero_le_one.trans one_le_ec)] at low
  have low := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans one_le_ec) ENNReal.toReal_nonneg)).1 low
  have e59 : eta = 1 / 2 ^ 59 := by unfold eta; norm_num
  rw [e59]
  refine final_arith ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans ENNReal.ofReal_one.ge))
    (by linarith only [(delta0_le f fl hP).2, one_div_pos.2 (zero_lt_one.trans f.one_lt_M)]) δv εv one_le_ec
    mark_ec_near (y0 _ _ (sqrt_nonneg _))
    ((near _ _ (sqrt_nonneg _)).trans (shift_cost hφ.le φ1 hb.1 hb.2 β10 φβ S.s0 sβ w0 w1 (sqrt_nonneg _) ?_ ?_))
    ((near _ _ (sqrt_nonneg _)).trans (shift_cost hφ.le φ1 hb.1 hb.2 β10 φβ S.s0 sβ w0 w1 (sqrt_nonneg _) ?_ ?_))
    (ENNReal.toReal_le_of_le_ofReal ?_ up) low
  · rw [abs_le]; constructor <;> linarith only [w0, s2, show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
  · rwa [sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · rw [δv, abs_le]; constructor <;> linarith only [w0, s2, show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
  · rwa [sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (zpow_pos two_pos _).le)
      (mul_nonneg (zero_le_one.trans one_le_ec) (y0 _ _ (sqrt_nonneg _)))) (zpow_pos two_pos _).le
end Rime.Constants
