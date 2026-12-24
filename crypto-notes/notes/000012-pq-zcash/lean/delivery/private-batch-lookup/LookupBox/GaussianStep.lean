import LookupBox.CheckedPass
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The Gaussian step of Theorem 1(b), after the Hint-MLWE reduction of Kim, Lee, Seo and Song (ePrint 2023/623): given h = N x + f, x is x0 + y. Ideal samplers. -/
open Finset Matrix Real
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace LookupBox.Gauss
noncomputable section

/-- 2r/(1 - r), r = exp(-pi/lam): the smoothing error of Z at width lam^(-1/2). -/
def eps (lam : ℝ) : ℝ := 2 * (exp (-π / lam) / (1 - exp (-π / lam)))
theorem r_lt {lam : ℝ} (h : 0 < lam) : exp (-π / lam) < 1 := exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) h)
theorem eps_pos {lam : ℝ} (h : 0 < lam) : 0 < eps lam := by have := sub_pos.2 (r_lt h); unfold eps; positivity

/-- Poisson summation in one dimension, any real centre. -/
theorem theta {a lam : ℝ} (ha : 0 < a) (hl : a ≤ lam) (c : ℝ) : |√a * ∑' k : ℤ, exp (-π * (a * (k - c) ^ 2)) - 1| ≤ eps lam := by
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := Complex.tsum_exp_neg_quadratic (a := ((a⁻¹ : ℝ) : ℂ)) (by simpa using ha) (Complex.I * c)
  set F : ℤ → ℂ := fun n => Complex.exp (-π * ((a⁻¹ : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * c) * n) with hF
  have e : ((√a * ∑' k : ℤ, exp (-π * (a * (k - c) ^ 2)) : ℝ) : ℂ) = ∑' n, F n := by
    rw [h, Complex.ofReal_mul, Complex.ofReal_tsum]; congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (inv_pos.2 ha).le, ← sqrt_eq_rpow, sqrt_inv]; simp
    · refine tsum_congr fun k => ?_
      rw [← mul_assoc Complex.I, Complex.I_mul_I]; push_cast; congr 1; field_simp; ring
  set r := exp (-π / lam)
  have r1 : r < 1 := r_lt (ha.trans_le hl)
  have g := (hasSum_geometric_of_lt_one (exp_pos _).le r1).mul_left r
  have nb (z : ℤ) (n : ℕ) (hz : (z : ℝ) ^ 2 = (n + 1) ^ 2) : ‖F z‖ ≤ r * r ^ n := by
    have : ‖F z‖ = exp (-π * a⁻¹ * (z : ℝ) ^ 2) := by
      rw [hF, Complex.norm_exp]; congr 1
      rw [show (-π * ((a⁻¹ : ℝ) : ℂ) * z ^ 2 + 2 * π * (Complex.I * c) * z : ℂ) = ((-π * a⁻¹ * (z : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * c * z : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; simp
    rw [this, hz, ← pow_succ', ← exp_nat_mul, exp_le_exp, div_eq_mul_inv]
    have i1 : lam⁻¹ ≤ a⁻¹ := inv_anti₀ ha hl
    have i0 : 0 < lam⁻¹ := inv_pos.2 (ha.trans_le hl)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : lam⁻¹ * (n + 1) ≤ a⁻¹ * (n + 1) ^ 2 := mul_le_mul i1 (by nlinarith) (by positivity) (by positivity)
    push_cast; nlinarith [pi_pos]
  have b1 (n : ℕ) := nb (n + 1) n (by push_cast; ring)
  have b2 (n : ℕ) := nb (-(n + 1)) n (by push_cast; ring)
  rw [← norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, e,
    tsum_of_add_one_of_neg_add_one (g.summable.of_norm_bounded b1) (g.summable.of_norm_bounded b2), show F 0 = 1 by simp [hF],
    Complex.ofReal_one, add_right_comm, add_sub_cancel_right, eps, two_mul]
  exact norm_add_le_of_le (tsum_of_norm_bounded g b1) (tsum_of_norm_bounded g b2)

def G (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-π * t))
theorem G_add (s t : ℝ) : G (s + t) = G s * G t := by rw [G, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl
theorem G_ne (t : ℝ) : G t ≠ 0 := by simp [G, exp_pos]
def lo (lam : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - eps lam)
def hi (lam : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + eps lam)

theorem theta' {a lam : ℝ} (ha : 0 < a) (hl : a ≤ lam) (he : eps lam < 1) (c : ℝ) :
    lo lam * ENNReal.ofReal (√a)⁻¹ ≤ ∑' k : ℤ, G (a * (k - c) ^ 2) ∧ ∑' k : ℤ, G (a * (k - c) ^ 2) ≤ hi lam * ENNReal.ofReal (√a)⁻¹ := by
  have t := abs_le.1 (theta ha hl c)
  have s : Summable fun k : ℤ => exp (-π * (a * (k - c) ^ 2)) := by
    by_contra n; rw [tsum_eq_zero_of_not_summable n] at t; linarith [t.1]
  have q := sqrt_pos.2 ha
  have := eps_pos (ha.trans_le hl)
  simp only [G, lo, hi]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) s, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  exact ⟨ENNReal.ofReal_le_ofReal ((mul_inv_le_iff₀' q).2 (by linarith)), ENNReal.ofReal_le_ofReal ((le_mul_inv_iff₀' q).2 (by linarith))⟩

abbrev V (n : ℕ) := Fin n → ℤ
def re {n : ℕ} (x : V n) : Fin n → ℝ := fun i => x i
def qf {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ := w ⬝ᵥ P *ᵥ w

/-- Gaussian mass of Z^n - c is flat in c for any form 0 < P <= lam (Schur complements, one coordinate at a time). -/
theorem flat {lam : ℝ} (he : eps lam < 1) : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), (∀ i j, P i j = P j i) → (∀ w ≠ 0, 0 < qf P w) →
    (∀ w, qf P w ≤ lam * (w ⬝ᵥ w)) → ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ c,
      lo lam ^ n * κ ≤ ∑' y : V n, G (qf P (re y - c)) ∧ ∑' y : V n, G (qf P (re y - c)) ≤ hi lam ^ n * κ
  | 0, P, _, _, _ => ⟨1, one_ne_zero, ENNReal.one_ne_top, fun c => by simp [qf, G]⟩
  | n+1, P, hs, hp, hu => by
    let b : Fin n → ℝ := fun i => P 0 i.succ
    have q (t : ℝ) (v : Fin n → ℝ) : qf P (Fin.cons t v) = P 0 0 * t ^ 2 + 2 * t * (b ⬝ᵥ v) + qf (of fun i j => P i.succ j.succ) v := by
      simp only [qf, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, of_apply, mul_add, sum_add_distrib, b,
        hs (Fin.succ _) 0, mul_sum]
      rw [two_mul, sum_congr rfl fun i _ => add_mul t t _, sum_add_distrib, sum_congr rfl fun i _ => show v i * (P 0 i.succ * t) = t * (P 0 i.succ * v i) by ring]
      ring
    have nz {t : ℝ} {v : Fin n → ℝ} (h : t ≠ 0 ∨ v ≠ 0) : (Fin.cons t v : Fin (n+1) → ℝ) ≠ 0 := fun e =>
      h.elim (· (congrFun e 0)) (· (funext fun i => congrFun e i.succ))
    have dd (t : ℝ) (v : Fin n → ℝ) : (Fin.cons t v : Fin (n+1) → ℝ) ⬝ᵥ Fin.cons t v = t * t + v ⬝ᵥ v := by simp [dotProduct, Fin.sum_univ_succ]
    have a0 : 0 < P 0 0 := by have := hp _ (nz (v := 0) (.inl one_ne_zero)); rw [q] at this; simpa [qf] using this
    have al : P 0 0 ≤ lam := by have := hu (Fin.cons 1 0); rw [q, dd] at this; simpa [qf] using this
    let S : Matrix (Fin n) (Fin n) ℝ := of fun i j => P i.succ j.succ - b i * b j / P 0 0
    have k (t : ℝ) (v : Fin n → ℝ) : qf P (Fin.cons t v) = P 0 0 * (t + b ⬝ᵥ v / P 0 0) ^ 2 + qf S v := by
      have : qf S v = qf (of fun i j => P i.succ j.succ) v - (b ⬝ᵥ v) * (b ⬝ᵥ v) / P 0 0 := by
        simp only [qf, S, mulVec, dotProduct, of_apply, sub_mul, mul_sub, sum_sub_distrib, mul_sum, sum_mul, sum_div]
        congr 1; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [q, this]; field_simp; ring
    obtain ⟨κ, k0, k1, h⟩ := flat he n S (fun i j => by simp only [S, of_apply, hs i.succ, mul_comm])
      (fun v hv => by have := hp _ (nz (t := -(b ⬝ᵥ v / P 0 0)) (.inr hv)); rw [k] at this; simpa using this)
      (fun v => by have := hu (Fin.cons 0 v); rw [k, dd] at this; nlinarith [mul_nonneg a0.le (sq_nonneg (0 + b ⬝ᵥ v / P 0 0))])
    refine ⟨ENNReal.ofReal (√(P 0 0))⁻¹ * κ, mul_ne_zero (by simpa using a0) k0, ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1, fun c => ?_⟩
    have e : ∑' y : V (n+1), G (qf P (re y - c)) = ∑' v : V n,
        (∑' t : ℤ, G (P 0 0 * (t - (c 0 - b ⬝ᵥ (re v - Fin.tail c) / P 0 0)) ^ 2)) * G (qf S (re v - Fin.tail c)) := by
      rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
      refine tsum_congr fun v => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun t => ?_
      have : re (Fin.consEquiv (fun _ => ℤ) (t, v)) - c = Fin.cons (t - c 0) (re v - Fin.tail c) := by
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [re, Fin.tail, Fin.consEquiv]
      rw [this, k, G_add]; congr 4; ring
    rw [e, pow_succ', pow_succ', mul_mul_mul_comm, mul_mul_mul_comm (hi lam)]
    constructor
    · refine (mul_le_mul_right (h (Fin.tail c)).1 _).trans ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun v => mul_le_mul_left (theta' a0 al he _).1 _
    · refine le_trans ?_ (mul_le_mul_right (h (Fin.tail c)).2 _)
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun v => mul_le_mul_left (theta' a0 al he _).2 _

variable {n r : ℕ}
def Z (P : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : ℝ≥0∞ := ∑' y : V n, G (qf P (re y - c))
theorem Z_ne (P : Matrix (Fin n) (Fin n) ℝ) (c) : Z P c ≠ 0 := fun h => G_ne _ (ENNReal.tsum_eq_zero.1 h 0)
open Classical in
/-- The discrete Gaussian on Z^n with weight exp(-pi (y - c)^T P (y - c)); P is the inverse covariance. -/
def DG (P : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : PMF (V n) :=
  if h : Z P c ≠ ∞ then PMF.normalize _ (Z_ne P c) h else PMF.pure 0
theorem DG_apply {P : Matrix (Fin n) (Fin n) ℝ} {c} (h : Z P c ≠ ∞) (y) : DG P c y = G (qf P (re y - c)) * (Z P c)⁻¹ := by
  rw [DG, dite_eq_left h]; rfl
/-- D_(Z^n, s) for a = s^2. -/
def sph (n : ℕ) (a : ℝ) : PMF (V n) := DG (a⁻¹ • 1) 0
theorem dp0 (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _
theorem dp1 {w : Fin n → ℝ} (h : w ≠ 0) : 0 < w ⬝ᵥ w := (dp0 w).lt_of_ne fun e => h (dotProduct_self_eq_zero.1 e.symm)
theorem qf_one (a : ℝ) (w : Fin n → ℝ) : qf (a • 1) w = a * (w ⬝ᵥ w) := by simp [qf, smul_mulVec]
theorem Z_fin {P : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ w, a * (w ⬝ᵥ w) ≤ qf P w) (c) : Z P c ≠ ∞ := by
  have e1 : eps 1 < 1 := by
    have : exp (-π / 1) < 1 / 3 := by
      rw [div_one, exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith [add_one_le_exp π, pi_gt_three])
    rw [eps, ← mul_div_assoc, div_lt_one (by linarith)]; linarith
  obtain ⟨κ, -, k1, f⟩ := flat e1 n (min a 1 • 1) (fun i j => by simp [one_apply, eq_comm])
    (fun w hw => by rw [qf_one]; exact mul_pos (lt_min ha one_pos) (dp1 hw))
    (fun w => by rw [qf_one]; exact mul_le_mul_of_nonneg_right (min_le_right ..) (dp0 w))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) k1) (le_trans (ENNReal.tsum_le_tsum fun y => ?_) (f c).2)
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith [pi_pos])))
  rw [qf_one]; exact (mul_le_mul_of_nonneg_right (min_le_left ..) (dp0 _)).trans (h _)
theorem sph_fin {a : ℝ} (ha : 0 < a) : Z (a⁻¹ • 1 : Matrix (Fin n) (Fin n) ℝ) 0 ≠ ∞ := Z_fin (inv_pos.2 ha) (fun _ => (qf_one ..).ge) _
theorem sph_apply {a : ℝ} (ha : 0 < a) (y : V n) : sph n a y = G (a⁻¹ * (re y ⬝ᵥ re y)) * (Z (a⁻¹ • 1 : Matrix (Fin n) (Fin n) ℝ) 0)⁻¹ := by
  rw [sph, DG_apply (sph_fin ha), sub_zero, qf_one]

/-- Two laws within the pointwise ratio h/l. -/
def Cl {α : Type*} (l h : ℝ≥0∞) (p q : PMF α) : Prop := ∀ x, l * p x ≤ h * q x ∧ l * q x ≤ h * p x
theorem Cl.of {α : Type*} {l h t : ℝ≥0∞} {p q : PMF α} (H : ∀ x, l * t * p x ≤ q x ∧ q x ≤ h * t * p x) : Cl l h p q := fun x => by
  have a : l * t ≤ 1 := by simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using ENNReal.tsum_le_tsum fun x => (H x).1
  have b : 1 ≤ h * t := by simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using ENNReal.tsum_le_tsum fun x => (H x).2
  exact ⟨calc l * p x = 1 * (l * p x) := (one_mul _).symm
      _ ≤ h * t * (l * p x) := mul_le_mul_left b _
      _ = h * (l * t * p x) := by ring
      _ ≤ _ := mul_le_mul_right (H x).1 _,
    calc l * q x ≤ l * (h * t * p x) := mul_le_mul_right (H x).2 _
      _ = l * t * (h * p x) := by ring
      _ ≤ 1 * (h * p x) := mul_le_mul_left a _
      _ = _ := one_mul _⟩
theorem Cl.bind {α β : Type*} {l h : ℝ≥0∞} {p q : PMF α} (H : Cl l h p q) (f : α → PMF β) : Cl l h (p.bind f) (q.bind f) := fun y => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
  exact ⟨ENNReal.tsum_le_tsum fun x => mul_le_mul_left (H x).1 _, ENNReal.tsum_le_tsum fun x => mul_le_mul_left (H x).2 _⟩
theorem Cl.under {α β : Type*} {l h : ℝ≥0∞} (p : PMF α) {f g : α → PMF β} (H : ∀ x, Cl l h (f x) (g x)) : Cl l h (p.bind f) (p.bind g) := fun y => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm _ (p _)]
  exact ⟨ENNReal.tsum_le_tsum fun x => mul_le_mul_right (H x y).1 _, ENNReal.tsum_le_tsum fun x => mul_le_mul_right (H x y).2 _⟩
def Pr {α : Type*} (p : PMF α) (E : Set α) : ℝ := (p.toOuterMeasure E).toReal
theorem om_le {α : Type*} (p : PMF α) (E : Set α) : p.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
/-- The ratio ((1 + e)/(1 - e))^n is distance 2 n e. -/
theorem Cl.dist {α : Type*} {lam : ℝ} (h0 : 0 < lam) (he : eps lam < 1) {p q : PMF α} (H : Cl (lo lam ^ n) (hi lam ^ n) p q) (E : Set α) :
    |Pr p E - Pr q E| ≤ 2 * (n * eps lam) := by
  have e0 := eps_pos h0
  have one {p q : PMF α} (H : ∀ x, lo lam ^ n * p x ≤ hi lam ^ n * q x) : Pr p E - Pr q E ≤ 2 * (n * eps lam) := by
    have : lo lam ^ n * p.toOuterMeasure E ≤ hi lam ^ n * q.toOuterMeasure E := by
      simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun x => by by_cases m : x ∈ E <;> simp [m, H x]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top ENNReal.one_ne_top (om_le q E))) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, lo, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)] at this
    have p1 : Pr p E ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (om_le p E)
    have p0 : 0 ≤ Pr p E := ENNReal.toReal_nonneg
    have b : (1 - 2 * (n * eps lam)) * (1 + eps lam) ^ n ≤ (1 - eps lam) ^ n := by
      have d : 2 * eps lam / (1 + eps lam) ≤ 2 * eps lam := div_le_self (by linarith) (by linarith)
      have := one_add_mul_le_pow (a := -(2 * eps lam / (1 + eps lam))) (by linarith) n
      rw [show 1 + -(2 * eps lam / (1 + eps lam)) = (1 - eps lam) / (1 + eps lam) by field_simp; ring, div_pow, le_div_iff₀ (by positivity)] at this
      exact (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)).trans this
    have : (1 + eps lam) ^ n * ((1 - 2 * (n * eps lam)) * Pr p E) ≤ (1 + eps lam) ^ n * Pr q E :=
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right b p0)).trans this
    have := le_of_mul_le_mul_left this (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) e0.le]
  exact abs_sub_le_iff.2 ⟨one fun x => (H x).1, one fun x => (H x).2⟩

/-- (P^-1 - s)^-1, the inverse covariance of the reduction's y. -/
def prec2 (s : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := s⁻¹ • (1 - s • P)⁻¹ - s⁻¹ • 1
theorem map_add_apply {α : Type*} [AddCommGroup α] (p : PMF α) (y x : α) : p.map (· + y) x = p (x - y) := by
  classical simp [PMF.map_apply, ← sub_eq_iff_eq_add]

/-- Convolution: D_(c, P) is x0 + y, x0 ~ D_(s0), y ~ D_(c, (P^-1 - s0^2)^-1), if a <= P <= 1/(s0^2 + t) and 1/s0^2 + 1/t <= lam; s = s0^2. -/
theorem conv {s a t lam : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hm : s⁻¹ + t⁻¹ ≤ lam) (he : eps lam < 1) {P : Matrix (Fin n) (Fin n) ℝ} (sy : Pᵀ = P)
    (hl : ∀ w, a * (w ⬝ᵥ w) ≤ qf P w) (hu : ∀ w, qf P w ≤ (s + t)⁻¹ * (w ⬝ᵥ w)) (c : Fin n → ℝ) :
    prec2 s P * (1 - s • P) = P ∧
    Cl (lo lam ^ n) (hi lam ^ n) (DG P c) ((DG (prec2 s P) c).bind fun y => (sph n s).map (· + y)) := by
  set A := 1 - s • P with hA
  have Av (v : Fin n → ℝ) : A *ᵥ v ⬝ᵥ v = v ⬝ᵥ v - s * qf P v := by simp [hA, sub_mulVec, smul_mulVec, qf, dotProduct_comm v]
  obtain ⟨k, k0', hk⟩ : ∃ k, 0 < k ∧ k = (s + t) / t := ⟨_, by positivity, rfl⟩
  have A2 (v : Fin n → ℝ) : v ⬝ᵥ v ≤ k * (A *ᵥ v ⬝ᵥ v) := by
    have := mul_le_mul_of_nonneg_left (hu v) (mul_pos k0' hs).le
    rw [show k * s * ((s + t)⁻¹ * v ⬝ᵥ v) = k * v ⬝ᵥ v - v ⬝ᵥ v by rw [hk]; field_simp; ring] at this
    rw [Av]; linarith
  have As : Aᵀ = A := by simp [hA, sy]
  have un : IsUnit A.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w e => by
    by_contra c; have := A2 (v - w); rw [mulVec_sub, e, sub_self, zero_dotProduct] at this; linarith [dp1 (sub_ne_zero.2 c)])
  have q3 (v : Fin n → ℝ) : qf (s⁻¹ • A⁻¹) (A *ᵥ v) = s⁻¹ * (A *ᵥ v ⬝ᵥ v) := by simp [qf, smul_mulVec, nonsing_inv_mul _ un]
  have su (w : Fin n → ℝ) : ∃ v, w = A *ᵥ v := ⟨A⁻¹ *ᵥ w, by simp [mul_nonsing_inv _ un]⟩
  have si := inv_pos.2 hs
  obtain ⟨κ, k0, k1, f⟩ := flat he n (s⁻¹ • A⁻¹) (fun i j => by
      have : (s⁻¹ • A⁻¹)ᵀ = s⁻¹ • A⁻¹ := by rw [transpose_smul, transpose_nonsing_inv, As]
      exact congrFun (congrFun this j) i)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := su w
      rw [q3]; exact mul_pos si (pos_of_mul_pos_right ((dp1 (w := v) fun e => hw (by simp [e])).trans_le (A2 v)) k0'.le))
    (fun w => by
      obtain ⟨v, rfl⟩ := su w
      have := dp0 (k • A *ᵥ v - v)
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v (A *ᵥ v)] at this
      have h1 : A *ᵥ v ⬝ᵥ v ≤ k * (A *ᵥ v ⬝ᵥ A *ᵥ v) := le_of_mul_le_mul_left (by linarith [A2 v]) k0'
      rw [q3]
      refine (mul_le_mul_of_nonneg_left h1 si.le).trans ?_
      rw [← mul_assoc, show s⁻¹ * k = s⁻¹ + t⁻¹ by rw [hk]; field_simp; ring]
      exact mul_le_mul_of_nonneg_right hm (dp0 _))
  have id (x y : V n) : G (qf (prec2 s P) (re y - c)) * G (s⁻¹ * (re (x - y) ⬝ᵥ re (x - y))) =
      G (qf P (re x - c)) * G (qf (s⁻¹ • A⁻¹) (re y - (c + A *ᵥ (re x - c)))) := by
    rw [← G_add, ← G_add, ← sub_sub, show re (x - y) = (re x - c) - (re y - c) by funext i; simp [re]]
    generalize re x - c = z
    obtain ⟨v, e⟩ := su (re y - c)
    have : qf (prec2 s P) (A *ᵥ v) = qf (s⁻¹ • A⁻¹) (A *ᵥ v) - s⁻¹ * (A *ᵥ v ⬝ᵥ A *ᵥ v) := by
      generalize A *ᵥ v = w
      rw [← qf_one, prec2, qf, sub_mulVec, dotProduct_sub]; rfl
    have t : A *ᵥ z ⬝ᵥ v = A *ᵥ v ⬝ᵥ z := by rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, As]
    rw [e, this, ← mulVec_sub, q3, q3, mulVec_sub]
    simp only [sub_dotProduct, dotProduct_sub, t, Av z, dotProduct_comm z (A *ᵥ v)]
    congr 1; field_simp; ring
  have zp := Z_fin ha hl c
  set Z0 := Z (s⁻¹ • 1 : Matrix (Fin n) (Fin n) ℝ) 0
  have z2 : Z (prec2 s P) c ≠ ∞ := by
    have : Z (prec2 s P) c * Z0 ≤ Z P c * (hi lam ^ n * κ) := by
      have e (y : V n) : Z0 = ∑' x : V n, G (s⁻¹ * (re (x - y) ⬝ᵥ re (x - y))) := by
        rw [← (Equiv.addRight y).tsum_eq]; simp [Z0, Z, qf_one]
      rw [Z, Z, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, tsum_congr fun y => by rw [e y, ← ENNReal.tsum_mul_left], ENNReal.tsum_comm]
      exact ENNReal.tsum_le_tsum fun x => by simp only [id, ENNReal.tsum_mul_left]; exact mul_le_mul_right (f _).2 _
    intro t
    rw [t, ENNReal.top_mul (Z_ne _ _)] at this
    exact ENNReal.mul_ne_top zp (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) k1) (top_le_iff.1 this)
  refine ⟨by rw [prec2, ← hA, sub_mul, smul_mul, smul_mul, nonsing_inv_mul _ un, one_mul, hA, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne']; simp,
    Cl.of (t := κ * Z P c * ((Z (prec2 s P) c)⁻¹ * Z0⁻¹)) fun x => ?_⟩
  have e (t : ℝ≥0∞) : t * (κ * Z P c * ((Z (prec2 s P) c)⁻¹ * Z0⁻¹)) * DG P c x = G (qf P (re x - c)) * (t * κ) * ((Z (prec2 s P) c)⁻¹ * Z0⁻¹) := by
    rw [DG_apply zp, ← mul_one (G _ * _ * _), ← ENNReal.mul_inv_cancel (Z_ne P c) zp]; ring
  simp only [e, PMF.bind_apply, map_add_apply, DG_apply z2, sph_apply hs, mul_mul_mul_comm (G _) (_⁻¹), id, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_left]
  exact ⟨mul_le_mul_left (mul_le_mul_right (f _).1 _) _, mul_le_mul_left (mul_le_mul_right (f _).2 _) _⟩

variable (N : Matrix (Fin r) (Fin n) ℤ) (s a b : ℝ)
def NR : Matrix (Fin r) (Fin n) ℝ := N.map (↑)
def prec : Matrix (Fin n) (Fin n) ℝ := a⁻¹ • 1 + b⁻¹ • ((NR N)ᵀ * NR N)
def cen (h : V r) : Fin n → ℝ := (prec N a b)⁻¹ *ᵥ (b⁻¹ • (NR N)ᵀ *ᵥ re h)
/-- the law of (x, h): x ~ D_(s1), f ~ D_(sf), h = N x + f; a = s1^2, b = sf^2 -/
def real : PMF (V n × V r) := (sph n a).bind fun x => (sph r b).map fun f => (x, f + N *ᵥ x)
/-- the reduction's draw, free of x0: h by its true law, then y -/
def aux : PMF (V n × V r) := ((real N a b).map Prod.snd).bind fun h => (DG (prec2 s (prec N a b)) (cen N a b h)).map (·, h)
def sim : PMF (V n × V r) := (aux N s a b).bind fun p => (sph n s).map fun x0 => (x0 + p.1, p.2)

theorem map_pair {α β : Type*} (p : PMF α) (h h' : β) (x : α) [Decidable (h' = h)] : p.map (·, h) (x, h') = if h' = h then p x else 0 := by
  classical rw [PMF.map_apply]; by_cases e : h' = h <;> simp [e]

variable {N s a b}
/-- The Gaussian step: if |N| <= beta, 1/s1^2 + beta^2/sf^2 <= 1/(s0^2 + t) and 1/s0^2 + 1/t <= lam, then (x, h) and (x0 + y, h)
    are within ((1+e)/(1-e))^n, e = eps lam. -/
theorem gauss_step {β t lam : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hl' : s⁻¹ + t⁻¹ ≤ lam) (he : eps lam < 1)
    (hN : ∀ w, (NR N *ᵥ w) ⬝ᵥ (NR N *ᵥ w) ≤ β ^ 2 * (w ⬝ᵥ w)) (hw : a⁻¹ + β ^ 2 / b ≤ (s + t)⁻¹) :
    Cl (lo lam ^ n) (hi lam ^ n) (real N a b) (sim N s a b) := by
  classical
  have q (w : Fin n → ℝ) : qf (prec N a b) w = a⁻¹ * (w ⬝ᵥ w) + b⁻¹ * ((NR N *ᵥ w) ⬝ᵥ (NR N *ᵥ w)) := by
    simp only [qf, prec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_mulVec w, vecMul_transpose]
  have hl (w) : a⁻¹ * (w ⬝ᵥ w) ≤ qf (prec N a b) w := by rw [q]; exact le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hb).le (dp0 _))
  have un : IsUnit (prec N a b).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w e => by
    by_contra c; have := hl (v - w); rw [qf, mulVec_sub, e, sub_self, dotProduct_zero] at this
    linarith [mul_pos (inv_pos.2 ha) (dp1 (sub_ne_zero.2 c))])
  have zp := Z_fin (inv_pos.2 ha) hl
  obtain ⟨m, hm⟩ : ∃ m : V r → ℝ≥0∞, ∀ x h, real N a b (x, h) = m h * DG (prec N a b) (cen N a b h) x := by
    refine ⟨fun h => G (b⁻¹ * (re h ⬝ᵥ re h) - qf (prec N a b) (cen N a b h)) * Z (prec N a b) (cen N a b h) *
      ((Z (a⁻¹ • 1 : Matrix (Fin n) (Fin n) ℝ) 0)⁻¹ * (Z (b⁻¹ • 1 : Matrix (Fin r) (Fin r) ℝ) 0)⁻¹), fun x h => ?_⟩
    have e1 : real N a b (x, h) = sph n a x * sph r b (h - N *ᵥ x) := by
      rw [real, PMF.bind_apply, tsum_eq_single x fun y hy => by simp [PMF.map_apply, hy.symm]]
      simp [PMF.map_apply, ← sub_eq_iff_eq_add]
    have e2 : re (h - N *ᵥ x) = re h - NR N *ᵥ re x := by funext i; simp [re, NR, mulVec, dotProduct]
    have e3 := CheckedPass.exponent (NR N) a b (re h) (cen N a b h) (re x) (by rw [← prec, cen, mulVec_mulVec, mul_nonsing_inv _ un, one_mulVec])
    rw [e1, sph_apply ha, sph_apply hb, mul_mul_mul_comm, ← G_add, e2, e3, G_add, DG_apply (zp _), ← mul_one (G _ * _ * _),
      ← ENNReal.mul_inv_cancel (Z_ne _ (cen N a b h)) (zp _)]
    simp only [qf, prec]; ring
  have mg (h) : (real N a b).map Prod.snd h = m h := by
    rw [PMF.map_apply, ENNReal.tsum_prod']; simp [hm, ENNReal.tsum_mul_left]
  have by1 : real N a b = ((real N a b).map Prod.snd).bind fun h => (DG (prec N a b) (cen N a b h)).map (·, h) := by
    ext ⟨x, h⟩; simp only [PMF.bind_apply, map_pair, mg, hm]; simp
  have by2 : sim N s a b = ((real N a b).map Prod.snd).bind fun h =>
      ((DG (prec2 s (prec N a b)) (cen N a b h)).bind fun y => (sph n s).map (· + y)).map (·, h) := by
    rw [sim, aux, PMF.bind_bind]; congr 1; funext h; simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
  rw [by2]; nth_rewrite 1 [by1]
  exact Cl.under _ fun h => (conv hs (inv_pos.2 ha) ht hl' he (by simp [prec]) hl (fun w => by
    have := CheckedPass.precision _ a b β ((s + t) / 2) hb hN (by rw [inv_div, div_eq_mul_inv 2]; linarith) w
    rwa [← q, mul_div_cancel₀ _ two_ne_zero] at this) _).2.bind _

/-- The widths s0 = 6.4 sqrt(2 pi), sf = 18.67 beta, t = 64 meet both conditions; s = s0^2. -/
theorem widths {β : ℝ} (h : 0 < β) : let s := 6.4 ^ 2 * (2 * π)
    (4 ^ 2 * s)⁻¹ + β ^ 2 / (18.67 * β) ^ 2 ≤ (s + 64)⁻¹ ∧ s⁻¹ + 64⁻¹ ≤ 2 / 8 ^ 2 := by
  intro s
  have e (c : ℝ) : β ^ 2 / (c * β) ^ 2 = (c ^ 2)⁻¹ := by rw [mul_pow, div_mul_cancel_right₀ (by positivity)]
  have l : 257.35 ≤ s := by unfold s; linarith [pi_gt_d4]
  have u : s ≤ 257.36 := by unfold s; linarith [pi_lt_d4]
  have a : (4 ^ 2 * s)⁻¹ ≤ (4 ^ 2 * 257.35)⁻¹ := by gcongr
  have b : (257.36 + 64 : ℝ)⁻¹ ≤ (s + 64)⁻¹ := by gcongr
  have c : s⁻¹ ≤ 257.35⁻¹ := by gcongr
  rw [e]; constructor <;> norm_num at * <;> linarith
/-- At lam = 1/32 the error per coordinate is below 2^-144. -/
theorem eps8 : eps (2 / 8 ^ 2) < 2⁻¹ ^ 144 := by
  have : exp (-π / (2 / 8 ^ 2)) < (2 ^ 145 + 1)⁻¹ := by
    rw [show -π / (2 / 8 ^ 2) = -(32 * π) by ring, exp_neg]
    refine inv_strictAnti₀ (by positivity) ?_
    have h1 : exp (100 + 0.528) ≤ exp (32 * π) := exp_le_exp.2 (by linarith [pi_gt_d4])
    have h2 : (2.7182818283 : ℝ) ^ 100 ≤ exp 100 := by
      rw [show (100 : ℝ) = (100 : ℕ) * 1 by norm_num, exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    have h3 := quadratic_le_exp_of_nonneg (x := 0.528) (by norm_num)
    rw [exp_add] at h1
    exact lt_of_lt_of_le (by norm_num) ((mul_le_mul h2 h3 (by norm_num) (exp_pos _).le).trans h1)
  have p := exp_pos (-π / (2 / 8 ^ 2))
  rw [lt_inv_comm₀ p (by positivity), ← one_div, lt_div_iff₀ p] at this
  rw [eps, ← mul_div_assoc, div_lt_iff₀ (by nlinarith), inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]; nlinarith

/-! One hop of the reduction. Samples La x are additive in x = (secret, errors); U holds the rows that turn uniform, Kk own keys. -/
variable {U Kk : Type*} [AddCommGroup U] [AddCommGroup Kk] [Fintype U] (La : V n →+ U × Kk) (N s a b)
/-- what A is given: unrounded w = La x + (mu, 0) and h -/
def view (μ : U) : PMF ((U × Kk) × V r) := (real N a b).map fun p => (La p.1 + (μ, 0), p.2)
/-- the reduction on a challenge ch -/
def red (μ : U) (ch : U × Kk) : PMF ((U × Kk) × V r) := (aux N s a b).map fun p => (ch + La p.1 + (μ, 0), p.2)
def chReal : PMF (U × Kk) := (sph n s).map La
def chIdeal : PMF (U × Kk) := (sph n s).bind fun x0 => (PMF.uniformOfFintype U).map (·, (La x0).2)
theorem unif_add (y : U) : (PMF.uniformOfFintype U).map (· + y) = PMF.uniformOfFintype U := by ext x; rw [map_add_apply]; simp
/-- On an ideal challenge: uniform rows beside (keys of x0 + y, h); mu is gone. -/
theorem red_ideal (μ : U) : (chIdeal s La).bind (red N s a b La μ) =
    (sim N s a b).bind fun p => (PMF.uniformOfFintype U).map fun u => ((u, (La p.1).2), p.2) := by
  simp only [chIdeal, sim, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (aux N s a b)]
  congr 1; funext x0
  simp only [red, PMF.map]
  rw [PMF.bind_comm]
  congr 1; funext p
  conv_rhs => rw [← unif_add ((La p.1).1 + μ), PMF.bind_map]
  congr 1; funext u
  simp [add_assoc, Prod.add_def]
theorem red_real (μ : U) : (chReal s La).bind (red N s a b La μ) = (sim N s a b).map fun p => (La p.1 + (μ, 0), p.2) := by
  simp only [chReal, sim, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, red, map_add]
  exact PMF.bind_comm ..
/-- h keeps its true law N x* + f*: after a hop with no own keys the same f serves the next hop, exactly. -/
theorem sim_snd : (sim N s a b).map Prod.snd = (real N a b).map Prod.snd := by
  simp only [sim, aux, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind]
  conv_rhs => rw [← PMF.bind_pure (PMF.map _ _)]
  congr 1; funext h
  simp [Function.comp_def, PMF.map]

end
end LookupBox.Gauss
