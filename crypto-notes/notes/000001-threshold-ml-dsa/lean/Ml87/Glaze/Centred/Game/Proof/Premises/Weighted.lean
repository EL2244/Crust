import Ml87.Glaze.Centred.Game.Proof.Premises.Sums
-- A copy of `Glaze.Centred.Game.Proof.Premises.Weighted` at the constants of ML-DSA-87.
/-! # Masses near a multiple of a distribution give a weight with a small moment -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

variable {Y : Type} [Countable Y]

theorem mean_ofReal (Q : PMF Y) {f : Y → ℝ} {C : ℝ} (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ C) :
    letI : MeasurableSpace Y := ⊤
    mean Q (fun y => .ofReal (f y)) = .ofReal (∫ y, f y ∂Q.toMeasure) := by
  letI : MeasurableSpace Y := ⊤
  haveI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable C
    (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y)) (.of_forall h0), lintegral_countable']
  exact tsum_congr fun y => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

theorem eps_le : (2 : ℝ) ^ (-40.5 : ℝ) ≤ 2⁻¹ ^ 40 := Glaze.Proof.two_rpow_le 40 (by norm_num)
theorem le_eps : (2 : ℝ)⁻¹ ^ 41 ≤ 2 ^ (-40.5 : ℝ) := by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num)]
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

/-- A number within `1 + 2⁻⁸⁰` of `K (1 + e) q` is `K w q` for a `w` near one. -/
theorem exists_near {r q : ℝ≥0∞} {K e : ℝ} (hK : 0 < K) (hq : q ≠ ⊤) (he : |e| ≤ 2 ^ (-40.5 : ℝ))
    (h : Within (.ofReal (1 + 2⁻¹ ^ 80)) r (.ofReal (K * (1 + e)) * q)) :
    ∃ w : ℝ, |w - 1| ≤ 1.0002 * 2 ^ (-40.5 : ℝ) ∧ r = .ofReal (K * w) * q := by
  have e1 := eps_le; have e2 := le_eps
  generalize (2 : ℝ) ^ (-40.5 : ℝ) = ε at *
  obtain ⟨a, b⟩ := abs_le.1 he
  have p : 0 < 1 + e := by norm_num at e1; linarith
  by_cases q0 : q = 0
  · refine ⟨1, by norm_num; positivity, ?_⟩
    have := h.1; rw [q0] at this ⊢; simpa using this
  have rt : r ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h.1
  have qp := ENNReal.toReal_pos q0 hq
  have u := ENNReal.toReal_mono (by finiteness) h.1
  have l := ENNReal.toReal_mono (by finiteness) h.2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 80 by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ K * (1 + e) by positivity)] at u l
  refine ⟨r.toReal / (K * q.toReal), ?_, ?_⟩
  · set x := r.toReal / (K * q.toReal) with hx
    have ex : r.toReal = x * (K * q.toReal) := by rw [hx]; field_simp
    have kq : 0 < K * q.toReal := by positivity
    have u' : x ≤ (1 + 2⁻¹ ^ 80) * (1 + e) := le_of_mul_le_mul_right (by rw [← ex]; linarith) kq
    have l' : 1 + e ≤ (1 + 2⁻¹ ^ 80) * x := le_of_mul_le_mul_right (by rw [mul_assoc, ← ex]; linarith) kq
    have s : (2 : ℝ)⁻¹ ^ 80 ≤ ε / 10 ^ 5 := by norm_num at e2 ⊢; linarith
    have s0 : (0 : ℝ) ≤ 2⁻¹ ^ 80 := by positivity
    have s1 : ε ≤ 1 / 100 := by norm_num at e1 ⊢; linarith
    generalize (2 : ℝ)⁻¹ ^ 80 = δ at *
    have x2 : x ≤ 2 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  · rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal qp.le]
    rw [show K * (r.toReal / (K * q.toReal)) * q.toReal = r.toReal by field_simp, ENNReal.ofReal_toReal rt]

theorem weighted (Q : PMF Y) {R R' X : Y → ℝ≥0∞} {K α : ℝ} {m : ℕ} (hK : 0 < K) (hα : 2 ≤ α ∧ α ≤ 2 ^ 28) (hm : m ≤ 128)
    (near : ∀ y, ∃ e, |e| ≤ 2 ^ (-40.5 : ℝ) ∧ Within (.ofReal (1 + 2⁻¹ ^ 80)) (R y) (.ofReal (K * (1 + e)) * Q y))
    (most : ∀ y, R' y ≤ .ofReal (1 + m * 2 ^ (-67.8 : ℝ)) * R y) (add : ∀ y, R' y ≤ R y + X y)
    (sum : ∑' y, X y ≤ .ofReal (K * (2.49 * m * 2⁻¹ ^ 77))) :
    ∃ Ξ : Y → ℝ≥0∞, mean Q (Ξ · ^ α) ≤ .ofReal (exp (α * releasePrice α (2 ^ (-40.5 : ℝ)) m)) ∧
      ∀ y, R' y ≤ (∑' z, R z) * Q y * Ξ y := by
  letI : MeasurableSpace Y := ⊤
  haveI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  choose e he hw using near
  choose w w1 w2 using fun y => exists_near hK (Q.apply_ne_top y) (he y) (hw y)
  have e1 := eps_le; have e0 : (0 : ℝ) < 2 ^ (-40.5 : ℝ) := by positivity
  have t0 : (0 : ℝ) ≤ m * 2 ^ (-67.8 : ℝ) := by positivity
  set ε : ℝ := 2 ^ (-40.5 : ℝ) with hε
  have es : ε ≤ 1 / 10 ^ 4 := e1.trans (by norm_num)
  obtain ⟨k0, k1, k2, k3⟩ := Glaze.Proof.near_of_bound Q.toMeasure (w := w) .of_discrete (by linarith) w1
  set μ := ∫ z, w z ∂Q.toMeasure
  have wl (y) : 0.999 ≤ w y := by linarith [(abs_le.1 (w1 y)).1]
  have wu (y) : w y ≤ 2 := by linarith [(abs_le.1 (w1 y)).2]
  have μ0 : 0.999 ≤ μ := by linarith [(abs_le.1 k0).1]
  have hb : 0 < 1 - 1.0002 * ε := by linarith
  have n2 (y) : |w y / μ - 1| ≤ 2.01 * ε := (k2 y).trans (by rw [div_le_iff₀ hb]; nlinarith)
  have tot : ∑' z, R z = .ofReal (K * μ) := by
    rw [ENNReal.ofReal_mul hK.le, ← mean_ofReal Q (fun y => by linarith [wl y]) wu, ← mean_mul]
    exact tsum_congr fun y => by rw [w2, mul_comm, ENNReal.ofReal_mul hK.le]
  have Rt (y) : R y ≠ ⊤ := by rw [w2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top y)
  have R't (y) : R' y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (most y)
  have Xt (y) : X y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum y).trans sum)
  let τ (y : Y) : ℝ := if R y = 0 then 0 else max 0 ((R' y).toReal / (R y).toReal - 1)
  have τ0 (y) : 0 ≤ τ y := by simp only [τ]; split_ifs; exacts [le_rfl, le_max_left ..]
  refine ⟨fun y => .ofReal (w y / μ * (1 + τ y)), Glaze.Proof.moment_mean hα.1 hα.2 e0.le le_rfl hm Q _ τ ?_ n2 ?_
    (fun y => ⟨τ0 y, ?_⟩) ?_, fun y => ?_⟩
  · rw [mean_ofReal Q (C := 3) (fun y => by have := wl y; positivity) fun y => by linarith [(abs_le.1 (n2 y)).2], k1,
      ENNReal.ofReal_one]
  · rw [mean_ofReal Q (C := (2.01 * ε) ^ 2) (fun y => sq_nonneg _) fun y => sq_le_sq' (abs_le.1 (n2 y)).1 (abs_le.1 (n2 y)).2]
    refine ENNReal.ofReal_le_ofReal (k3.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have : 0.9997 ≤ (1 - 1.0002 * ε) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ε]
  · simp only [τ]; split_ifs with z
    · exact t0
    · refine max_le t0 ?_
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (most y)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      rw [sub_le_iff_le_add', div_le_iff₀ (ENNReal.toReal_pos z (Rt y))]; exact this
  · have pt (y) : Q y * .ofReal (τ y) ≤ .ofReal (0.999 * K)⁻¹ * X y := by
      simp only [τ]; split_ifs with z
      · simp
      have rp := ENNReal.toReal_pos z (Rt y)
      have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Rt y, Xt y⟩) (add y)
      rw [ENNReal.toReal_add (Rt y) (Xt y)] at a
      have r : (R y).toReal = K * w y * (Q y).toReal := by
        rw [w2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := wl y; positivity)]
      have b : max 0 ((R' y).toReal / (R y).toReal - 1) ≤ (X y).toReal / (R y).toReal :=
        max_le (by positivity) (by rw [div_sub_one rp.ne']; gcongr; linarith)
      rw [← ENNReal.ofReal_toReal (Q.apply_ne_top y), ← ENNReal.ofReal_toReal (Xt y), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
      have q0 : 0 < (Q y).toReal := by
        by_contra c
        rw [le_antisymm (not_lt.1 c) ENNReal.toReal_nonneg, mul_zero] at r; exact rp.ne' r
      have := wl y
      rw [r, show (Q y).toReal * ((X y).toReal / (K * w y * (Q y).toReal)) = (w y * K)⁻¹ * (X y).toReal by field_simp]
      gcongr
    refine (ENNReal.tsum_le_tsum pt).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right sum _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ m * 2⁻¹ ^ 77 := by positivity
    rw [show (0.999 * K)⁻¹ * (K * (2.49 * m * 2⁻¹ ^ 77)) = 2.49 / 0.999 * (m * 2⁻¹ ^ 77) by field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) this
  · have wy := wl y
    have e : (∑' z, R z) * Q y * .ofReal (w y / μ * (1 + τ y)) = R y * .ofReal (1 + τ y) := by
      rw [tot, w2, ENNReal.ofReal_mul (p := w y / μ) (by positivity), ← show K * μ * (w y / μ) = K * w y by field_simp,
        ENNReal.ofReal_mul (p := K * μ) (by positivity)]
      ring
    rw [e]
    by_cases z : R y = 0
    · exact (most y).trans (by rw [z]; simp)
    have rp := ENNReal.toReal_pos z (Rt y)
    rw [← ENNReal.ofReal_toReal (R't y), ← ENNReal.ofReal_toReal (Rt y), ← ENNReal.ofReal_mul rp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (R' y).toReal / (R y).toReal - 1 ≤ τ y := by simp only [τ, if_neg z]; exact le_max_right ..
    rw [← div_le_iff₀' rp]; linarith

end Glaze.Game.Prem
