import NistP.Formulas.LowerBound.CurveSteps
import NistP.Formulas.LowerBound.TopForms

/-!
# One curve: top forms of programs of products

Comparisons of functions on `y² = x³ + a x + b`, with `a b ≠ 0` and no singular point. The result is in
`NistP.Formulas.LowerBound.CurveSeven`.
-/
set_option maxHeartbeats 400000
namespace NistP.LowerBound.OnCurve

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)

local macro "unfold_fn" : tactic => `(tactic|
  simp only [fnL, fnF, dX, dN, dL, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero,
    map_one] at *)

variable (a b) in
/-- The functions that are combinations of `1` and `n` where `x² = -a`; all polynomials in `x²` and `n` are. -/
noncomputable def Ev : Subalgebra K (Fn a b) where
  carrier := {g | ∃ c d : K, ∃ h, g = ι c + ι d * n + (x ^ 2 + ι a) * h}
  mul_mem' := by
    rintro _ _ ⟨c, d, h, rfl⟩ ⟨c', d', h', rfl⟩
    exact ⟨c * c' + 4 * b * (d * d'), c * d' + d * c',
      h * (ι c' + ι d' * n + (x ^ 2 + ι a) * h') + (ι c + ι d * n) * h' + 4 * ι d * ι d' * x, by
        simp only [map_add, map_mul, map_ofNat]
        linear_combination ι d * ι d' * fnN_sq (a := a) (b := b)⟩
  add_mem' := by
    rintro _ _ ⟨c, d, h, rfl⟩ ⟨c', d', h', rfl⟩
    exact ⟨c + c', d + d', h + h', by simp only [map_add]; ring⟩
  algebraMap_mem' c := ⟨c, 0, 0, by simp⟩

theorem n_mem : n ∈ Ev a b := ⟨0, 1, 0, by simp⟩
theorem xx_mem : x ^ 2 ∈ Ev a b := ⟨-a, 0, 1, by simp⟩
theorem ι_mem (c : K) : ι c ∈ Ev a b := (Ev a b).algebraMap_mem c
theorem l_mem : l ∈ Ev a b := ⟨-2 * a, 0, 3, by simp only [fnL, map_mul, map_neg, map_ofNat, map_zero]; ring⟩
theorem f_mem : f ∈ Ev a b := fnN_sq' (a := a) (b := b) ▸ pow_mem n_mem 2

theorem x_notMem {s : K} {g : Fn a b} (hg : g ∈ Ev a b) (h : g + ι s * x ∈ Ev a b) : s = 0 := by
  obtain ⟨c, d, r, e⟩ := sub_mem h hg
  obtain ⟨p, q, rfl⟩ := exists_parts r
  obtain ⟨e₀, -⟩ := parts_eq_zero (a := a) (b := b) (p := C c + (X ^ 2 + C a) * p - C s * X)
    (q := C (2 * d) + (X ^ 2 + C a) * q) (by rw [fnN] at e; unfold_fn; linear_combination -e)
  have z : C s * X - C c = 0 := eq_zero_of_dvd_of_natDegree_lt (p := X ^ 2 + C a) ⟨p, by linear_combination -e₀⟩ (by
    rw [show (X ^ 2 + C a : K[X]).natDegree = 2 by compute_degree!]; compute_degree!)
  simpa using congrArg (·.coeff 1) z

theorem poly_of_eq {P Q : K[X]} {r : Fn a b} (e : ofX a b P = ofX a b Q * r) : ∃ p, P = Q * p := by
  obtain ⟨p, q, rfl⟩ := exists_parts r
  exact ⟨p, sub_eq_zero.1 (parts_eq_zero (a := a) (b := b) (p := P - Q * p) (q := -(Q * q))
    (by simp only [map_sub, map_mul, map_neg]; linear_combination e)).1⟩

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
include h2 h3 ha hb

theorem phi_notMem {c k : K} (h : ι c * φ + ι k * f ∈ Ev a b) : c = 0 :=
  cancel h2 h3 ha hb 3 0 0 1 (neg_eq_zero.1 (x_notMem (a := a) (b := b) (s := -(2 ^ 3 * 3 ^ 0 * a ^ 0 * b ^ 1 * c))
    (add_mem (mul_mem (ι_mem c) (pow_mem (sub_mem xx_mem (ι_mem a)) 2)) (mul_mem (ι_mem k) f_mem))
    (by convert h using 1; simp only [dX, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring)))

theorem nu_notMem {c : K} (h : ι c * ν ∈ Ev a b) : c = 0 :=
  cancel h2 h3 ha hb 4 1 1 1 (x_notMem (a := a) (b := b)
    (g := ι (c * (16 * b ^ 2 + 4 * a ^ 3)) + ι 0 * n + (x ^ 2 + ι a) * (ι c * (-2 * x ^ 4 - 8 * ι a * x ^ 2 - 40 * ι b * x
      + 18 * ι a ^ 2)) - ι (c * (20 * a ^ 3))) (sub_mem ⟨_, _, _, rfl⟩ (ι_mem _))
    (by convert h using 1; unfold_fn; ring))

theorem lam_notMem {c : K} (h : ι c * lam ∈ Ev a b) : c = 0 := by
  have m : ∀ (k : K) (i : ℕ), ι k * (x ^ 2) ^ i ∈ Ev a b := fun k i => mul_mem (ι_mem k) (pow_mem xx_mem i)
  refine cancel h2 h3 ha hb 6 1 2 1 (neg_eq_zero.1 (x_notMem (a := a) (b := b)
    (s := -(2 ^ 6 * 3 ^ 1 * a ^ 2 * b ^ 1 * c)) (mul_mem (ι_mem c) (add_mem (add_mem (add_mem (add_mem (add_mem (m 3 4)
      (m (4 * a) 3)) (m (50 * a ^ 2) 2)) (m (4 * a ^ 3 + 192 * b ^ 2) 1)) (m (3 * a ^ 4 + 16 * a * b ^ 2) 0))
      ⟨0, 0, -48 * ι b * x ^ 3 + 176 * ι a * ι b * x, rfl⟩)) ?_))
  convert h using 1; unfold_fn; ring

omit h3 ha hb in
theorem of_n_dvd {g : Fn a b} (h : n ∣ g) (hp : pole g < 3) : g = 0 := by
  obtain ⟨r, rfl⟩ := h
  by_contra h0
  rw [pole_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), pole_fnN h2] at hp
  omega

omit h3 ha hb in
include hΔ in
theorem of_n_dvd_mul {g : Fn a b} {k : ℕ} (h : n ∣ l ^ k * g) : n ∣ g := by
  have u : ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * ι (4 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hΔ),
      map_one]
  have : IsCoprime n l := ⟨-(ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (18 * ι a * x - 27 * ι b) * n),
    ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (4 * (6 * ι a * x ^ 2 - 9 * ι b * x + 4 * ι a ^ 2)), by
      generalize (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ = v at u ⊢
      unfold_fn
      linear_combination u - ι v * (18 * ι a * x - 27 * ι b) * fnN_sq (a := a) (b := b)⟩
  exact this.pow_right.dvd_of_dvd_mul_left h

omit h3 ha hb in
include hΔ in
theorem scalar_of_n_dvd {c : K} {k : ℕ} {g r : Fn a b} (h : n ∣ g) (e : g = l ^ k * ι c + n * r) : c = 0 := by
  rw [e] at h
  have := of_n_dvd h2 (of_n_dvd_mul h2 hΔ ((dvd_add_left (dvd_mul_right _ _)).1 h)) (by rw [pole_algebraMap]; omega)
  simpa using this

variable (a b) in
/-- A form of weight `d` that is a product of top forms of inputs has one of these properties. -/
def Pure (d : ℕ) (s : Fn a b) : Prop := pole s ≤ d ∧
  (fnN a b ∣ s ∨ pole s < d ∨ ∃ i k, d = 2 * i + 4 * k ∧ ∃ r ∈ Ev a b, s = fnX a b ^ i * r)

omit h2 h3 ha hb in
theorem Pure.mul {d e : ℕ} {s t : Fn a b} (hs : Pure a b d s) (ht : Pure a b e t) : Pure a b (d + e) (s * t) := by
  have := pole_mul_le s t
  obtain ⟨p, hs⟩ := hs
  obtain ⟨q, ht⟩ := ht
  refine ⟨by omega, ?_⟩
  rcases hs with h | h | ⟨i, k, rfl, r, hr, rfl⟩
  · exact .inl (h.mul_right _)
  · exact .inr (.inl (by omega))
  rcases ht with h | h | ⟨i', k', rfl, r', hr', rfl⟩
  · exact .inl (h.mul_left _)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr ⟨i + i', k + k', by ring, r * r', mul_mem hr hr', by ring⟩)

omit h2 h3 ha hb in
theorem Pure.zero (d : ℕ) : Pure a b d 0 :=
  ⟨by rw [← map_zero (algebraMap K (Fn a b)), pole_algebraMap]; omega, .inl (dvd_zero _)⟩

omit h2 h3 ha hb in
theorem Pure.const (c : K) : Pure a b 0 (ι c) :=
  ⟨(pole_algebraMap c).le, .inr (.inr ⟨0, 0, rfl, _, ι_mem c, by simp⟩)⟩

omit h2 h3 ha hb in
theorem Pure.smul {d : ℕ} {s : Fn a b} (hs : Pure a b d s) (c : K) : Pure a b d (ι c * s) := by
  simpa using (Pure.const c).mul hs

omit h2 h3 ha hb in
theorem Pure.cases {j : ℕ} {s : Fn a b} (h : Pure a b (4 * j) s) : n ∣ s ∨ pole s < 4 * j ∨ s ∈ Ev a b := by
  obtain ⟨-, h | h | ⟨i, k, e, r, hr, rfl⟩⟩ := h
  exacts [.inl h, .inr (.inl h), .inr (.inr (by
    rw [show i = 2 * (j - k) by omega, pow_mul]; exact mul_mem (pow_mem xx_mem _) hr))]

omit ha hb in
theorem pole_targets {c : K} (hc : c ≠ 0) (k : K) :
    pole (ι c * φ + ι k * f) = 8 ∧ pole (ι c * ν) = 12 ∧ pole (ι c * lam) = 16 := by
  have e : ι c * φ + ι k * f = ofX a b (C c * dX a b + C k * (C 4 * (X ^ 3 + C a * X + C b))) := by
    simp only [fnF, ofX_C, ofX_X, map_add, map_mul, map_pow, map_ofNat]
  rw [e, ← ofX_C, ← map_mul, ← map_mul, pole_ofX, pole_ofX, pole_ofX, natDegree_C_mul hc, natDegree_C_mul hc,
    natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul hc, natDegree_dX]; compute_degree!),
    natDegree_C_mul hc, natDegree_dX, show (dN a b).natDegree = 6 by rw [dN]; compute_degree!,
    show (dL a b).natDegree = 8 by rw [dL]; compute_degree!]
  exact ⟨rfl, rfl, rfl⟩

omit h2 h3 ha hb in
theorem phi_eq : φ = l ^ 2 - 2 * x * n ^ 2 := by rw [← dblX_fn, dblX]; ring
omit h2 h3 ha hb in
theorem nu_eq : ν = n ^ 4 - 6 * x * l * n ^ 2 + 2 * l ^ 3 := by rw [← dblN_fn, dblN]; ring
omit h2 h3 ha hb in
theorem lam_eq : lam = 3 * φ ^ 2 + ι a * n ^ 4 := by
  rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, fnN_sq]; unfold_fn; ring

include hΔ

omit h3 ha hb in
theorem not_n_dvd_phi {c k : K} (h : n ∣ ι c * φ + ι k * f) : c = 0 :=
  scalar_of_n_dvd h2 hΔ (k := 2) (r := (ι k - 2 * ι c * x) * n) h (by rw [phi_eq, ← fnN_sq']; ring)

omit h3 ha hb in
theorem not_n_dvd_nu {c : K} (h : n ∣ ι c * ν) : c = 0 :=
  (mul_eq_zero.1 (scalar_of_n_dvd h2 hΔ (c := 2 * c) (k := 3) (r := ι c * (n ^ 3 - 6 * x * l * n)) h
    (by rw [nu_eq, map_mul, map_ofNat]; ring))).resolve_left h2

omit ha hb in
theorem not_n_dvd_lam {c : K} (h : n ∣ ι c * lam) : c = 0 :=
  (mul_eq_zero.1 (scalar_of_n_dvd h2 hΔ (c := 3 * c) (k := 4)
    (r := ι c * (ι a * n ^ 3 - 12 * x * l ^ 2 * n + 12 * x ^ 2 * n ^ 3)) h
    (by rw [lam_eq, phi_eq, map_mul, map_ofNat]; ring))).resolve_left h3

theorem not_pure_phi {c k : K} (h : Pure a b 8 (ι c * φ + ι k * f)) : c = 0 := by
  by_contra hc
  rcases Pure.cases (j := 2) h with h | h | h
  exacts [hc (not_n_dvd_phi h2 hΔ h), by rw [(pole_targets h2 h3 hc k).1] at h; omega, hc (phi_notMem h2 h3 ha hb h)]

theorem not_pure_nu {c : K} (h : Pure a b 12 (ι c * ν)) : c = 0 := by
  by_contra hc
  rcases Pure.cases (j := 3) h with h | h | h
  exacts [hc (not_n_dvd_nu h2 hΔ h), by rw [(pole_targets h2 h3 hc 0).2.1] at h; omega, hc (nu_notMem h2 h3 ha hb h)]

theorem not_pure_lam {c : K} (h : Pure a b 16 (ι c * lam)) : c = 0 := by
  by_contra hc
  rcases Pure.cases (j := 4) h with h | h | h
  exacts [hc (not_n_dvd_lam h2 h3 hΔ h), by rw [(pole_targets h2 h3 hc 0).2.2] at h; omega,
    hc (lam_notMem h2 h3 ha hb h)]

/-! ## Comparisons of coefficients -/

omit hΔ in
theorem phi_224 {c p q p1 q1 u0 u2 m : K}
    (e : ι c * φ = (ι p + ι q * x) * (ι p1 + ι q1 * x) * (ι u0 + ι u2 * x ^ 2 + ι m * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - p*p1*u0) (-8*b*c - p*q1*u0 - p1*q*u0) (-2*a*c - p*p1*u2 - q*q1*u0) (-p*q1*u2 - p1*q*u2) (c - q*q1*u2)
    0 0 0 0 (-m*p*p1) (-m*p*q1 - m*p1*q) (-m*q*q1) 0 0 0 0 (by unfold_fn; linear_combination e)
  exact pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 3 0 0 1 (by
    linear_combination -c * e1 - (p * q1 + p1 * q) * u0 * e4 + u0 * q * q1 * e3))

omit hΔ in
theorem phi_233 {c p q be be1 m m1 : K}
    (e : ι c * φ = (ι p + ι q * x) * (ι be * x + ι m * n) * (ι be1 * x + ι m1 * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - 4*b*m*m1*p) (-4*a*m*m1*p - 8*b*c - 4*b*m*m1*q) (-2*a*c - 4*a*m*m1*q - be*be1*p) (-be*be1*q - 4*m*m1*p)
    (c - 4*m*m1*q) 0 0 0 0 0 (-be*m1*p - be1*m*p) (-be*m1*q - be1*m*q) 0 0 0 0
    (by unfold_fn; linear_combination e + ι m * ι m1 * (ι p + ι q * x) * fnN_sq (a := a) (b := b))
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * m * m1 * p := ⟨_, rfl⟩
  have k₀ : a ^ 2 * c = b * P := by rw [hP]; linear_combination e0
  have k₁ : a * P = -9 * b * c := by rw [hP]; linear_combination -e1 + b * e4
  have k₂ : P ^ 2 = 3 * a * c ^ 2 := by
    rw [hP]; linear_combination -(4 * m * m1 * p) * e3 + (4 * m * m1 * q) * e2 - a * (4 * m * m1 * q + 3 * c) * e4
  exact pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 2 1 1 2 (by
    linear_combination -b * P * k₀ - b ^ 2 * k₂ + a * b * c * k₁))

omit hΔ in
theorem nu_66 {c A B D A1 B1 D1 : K}
    (e : ι c * ν = (ι A * x * l + ι B * x * n + ι D * f) * (ι A1 * x * l + ι B1 * x * n + ι D1 * f)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-16*D*D1*b^2 + 2*a^3*c + 16*b^2*c) (-4*A*D1*a*b - 4*A1*D*a*b - 32*D*D1*a*b + 8*a*b*c)
    (-A*A1*a^2 - 4*A*D1*a^2 - 4*A1*D*a^2 - 4*B*B1*b - 16*D*D1*a^2 + 10*a^2*c)
    (-12*A*D1*b - 12*A1*D*b - 4*B*B1*a - 32*D*D1*b - 40*b*c) (-6*A*A1*a - 16*A*D1*a - 16*A1*D*a - 32*D*D1*a - 10*a*c)
    (-4*B*B1) (-9*A*A1 - 12*A*D1 - 12*A1*D - 16*D*D1 - 2*c) 0 0 0 (-4*B*D1*b - 4*B1*D*b)
    (-A*B1*a - A1*B*a - 4*B*D1*a - 4*B1*D*a) 0 (-3*A*B1 - 3*A1*B - 4*B*D1 - 4*B1*D) 0 0
    (by unfold_fn; linear_combination e + ι B * ι B1 * x ^ 2 * fnN_sq (a := a) (b := b))
  have k : D * D1 - c = 0 := cancel h2 h3 ha hb 6 0 1 1 (by linear_combination a * e3 - a ^ 2 * e5 - 3 * e1)
  exact cancel h2 h3 ha hb 1 0 3 0 (by linear_combination e0 + 16 * b ^ 2 * k)

omit hΔ in
theorem nu_84 {c al A B D u0 u2 m : K}
    (e : ι c * ν = (ι al * φ + (ι A * l ^ 2 + ι B * l * n + ι D * f)) * (ι u0 + ι u2 * x ^ 2 + ι m * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-A*a^2*u0 - 4*B*a*b*m - 4*D*b*u0 + 2*a^3*c - a^2*al*u0 + 16*b^2*c) (-4*B*a^2*m - 4*D*a*u0 + 8*a*b*c + 8*al*b*u0)
    (-A*a^2*u2 - 6*A*a*u0 - 12*B*b*m - 4*D*b*u2 - a^2*al*u2 + 10*a^2*c + 2*a*al*u0)
    (-16*B*a*m - 4*D*a*u2 - 4*D*u0 + 8*al*b*u2 - 40*b*c) (-6*A*a*u2 - 9*A*u0 + 2*a*al*u2 - 10*a*c - al*u0)
    (-12*B*m - 4*D*u2) (-9*A*u2 - al*u2 - 2*c) 0 0 (-A*a^2*m - B*a*u0 - 4*D*b*m - a^2*al*m) (-4*D*a*m + 8*al*b*m)
    (-6*A*a*m - B*a*u2 - 3*B*u0 + 2*a*al*m) (-4*D*m) (-9*A*m - 3*B*u2 - al*m) 0 0
    (by have e' := e; unfold_fn; linear_combination e' + ι B * ι m * (ι a + 3 * x ^ 2) * fnN_sq (a := a) (b := b))
  have k : al * m = 0 := cancel h2 h3 ha hb 3 0 0 1 (by linear_combination o1 - a * o3)
  rcases mul_eq_zero.1 k with rfl | rfl
  · refine nu_notMem h2 h3 ha hb (a := a) (b := b) ?_
    rw [e, map_zero, zero_mul, zero_add]
    exact mul_mem (add_mem (add_mem (mul_mem (ι_mem _) (pow_mem l_mem 2)) (mul_mem (mul_mem (ι_mem _) l_mem) n_mem))
      (mul_mem (ι_mem _) f_mem)) (add_mem (add_mem (ι_mem _) (mul_mem (ι_mem _) xx_mem)) (mul_mem (ι_mem _) n_mem))
  by_contra hc
  have hu : u2 ≠ 0 := fun h0 => mul_ne_zero h2 hc (by rw [h0] at e6; linear_combination -e6)
  obtain rfl : D = 0 := (mul_eq_zero.1 (cancel h2 h3 ha hb 2 0 0 0 (v := D * u2)
    (by linear_combination -e5))).resolve_right hu
  have k₁ : al * u0 + a * c = 0 := cancel h2 h3 ha hb 3 0 0 1 (by linear_combination e1)
  have k₃ : al * u2 - 5 * c = 0 := cancel h2 h3 ha hb 3 0 0 1 (by linear_combination e3)
  have k₆ : 9 * A * u2 + 7 * c = 0 := by linear_combination -e6 - k₃
  have k₄ : 27 * A * u0 - 17 * a * c = 0 := by linear_combination -3 * e4 - 2 * a * k₆ + 6 * a * k₃ - 3 * k₁
  exact hc (pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 6 0 1 0 (by
    linear_combination -5 * c * k₄ - 27 * A * u0 * k₃ + 27 * A * u2 * k₁ - 3 * a * c * k₆)))

omit hΔ in
theorem phi_53 {c k s1 s2 s3 be m : K}
    (e : ι c * φ = (ι s1 * l + ι s2 * n + ι s3 * x * n) * (ι be * x + ι m * n) + ι k * f) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - 4*b*k - 4*b*m*s2) (-a*be*s1 - 4*a*k - 4*a*m*s2 - 8*b*c - 4*b*m*s3) (-2*a*c - 4*a*m*s3)
    (-3*be*s1 - 4*k - 4*m*s2) (c - 4*m*s3) 0 0 0 0 (-a*m*s1) (-be*s2) (-be*s3 - 3*m*s1) 0 0 0 0
    (by unfold_fn; linear_combination e + ι m * (ι s2 + ι s3 * x) * fnN_sq (a := a) (b := b))
  exact cancel h2 h3 ha hb 0 1 1 0 (by linear_combination a * e4 - e2)

theorem phi_62 {c k s1 s2 s3 p q : K}
    (e : ι c * φ = (ι s1 * x * l + ι s2 * x * n + ι s3 * f) * (ι p + ι q * x) + ι k * f) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - 4*b*k - 4*b*p*s3) (-4*a*k - a*p*s1 - 4*a*p*s3 - 8*b*c - 4*b*q*s3) (-2*a*c - a*q*s1 - 4*a*q*s3)
    (-4*k - 3*p*s1 - 4*p*s3) (c - 3*q*s1 - 4*q*s3) 0 0 0 0 0 (-p*s2) (-q*s2) 0 0 0 0
    (by unfold_fn; linear_combination e)
  by_contra hc
  have hq : q ≠ 0 := fun h0 => hc (by rw [h0] at e4; linear_combination e4)
  have k₂ : 2 * c + q * s1 + 4 * q * s3 = 0 := cancel h2 h3 ha hb 0 0 1 0 (by linear_combination -e2)
  have k₁ : 2 * q * s1 - 3 * c = 0 := by linear_combination -e4 - k₂
  have k₃ : 8 * q * s3 + 7 * c = 0 := by linear_combination 2 * k₂ - k₁
  have m₁ : c * (2 * a * p - 3 * b * q) = 0 := cancel h2 h3 ha hb 0 1 0 0 (by
    linear_combination 2 * q * e1 - 2 * a * q * e3 - 2 * a * p * k₁ + b * q * k₃)
  have m₀ : c * (2 * a ^ 2 * q + 3 * b * p * 3) = 0 := by
    linear_combination 2 * q * e0 - 2 * b * q * e3 - 3 * b * p * k₁
  exact mul_ne_zero hc (mul_ne_zero hΔ hq) (by linear_combination 2 * a * m₀ - 9 * b * m₁)

omit hΔ in
theorem nu_84' {c al be s1 s2 : K} (e : ι c * ν = (ι al * φ + ι be * x * f) * (ι s1 * l + ι s2 * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-a^3*al*s1 + 2*a^3*c + 16*b^2*c) (8*a*al*b*s1 - 4*a*b*be*s1 + 8*a*b*c) (-a^2*al*s1 - 4*a^2*be*s1 + 10*a^2*c)
    (24*al*b*s1 - 12*b*be*s1 - 40*b*c) (5*a*al*s1 - 16*a*be*s1 - 10*a*c) 0 (-3*al*s1 - 12*be*s1 - 2*c) 0 0
    (-a^2*al*s2) (8*al*b*s2 - 4*b*be*s2) (2*a*al*s2 - 4*a*be*s2) 0 (-al*s2 - 4*be*s2) 0 0
    (by unfold_fn; linear_combination e)
  exact cancel h2 h3 ha hb 6 0 1 1 (by linear_combination 3 * e1 - a * e3)

omit hΔ in
theorem nu_ne_phi_mul {c : K} {r : Fn a b} (e : ι c * ν = φ * r) : c = 0 := by
  by_contra hc
  obtain ⟨p, hp⟩ := poly_of_eq (a := a) (b := b) (P := C c * dN a b) (Q := dX a b) (r := r) (by rw [map_mul, ofX_C]; exact e)
  have d := congrArg natDegree hp
  have dN6 : (dN a b).natDegree = 6 := by rw [dN]; compute_degree!
  have p0 : p ≠ 0 := by rintro rfl; rw [natDegree_C_mul hc, dN6] at d; simp at d
  rw [natDegree_C_mul hc, dN6, natDegree_mul (fun h => by simpa [h] using natDegree_dX (a := a) (b := b)) p0,
    natDegree_dX] at d
  rw [TopForms.eq_quadratic (t := p) (by omega)] at hp
  generalize p.coeff 0 = p₀, p.coeff 1 = p₁, p.coeff 2 = p₂ at hp
  have e := congrArg (ofX a b) hp
  obtain ⟨-, -, e2, -, e4, e5, e6, -⟩ := coeffs (a := a) (b := b) h2 (c * (2 * a ^ 3 + 16 * b ^ 2) - a ^ 2 * p₀)
    (8 * a * b * c + 8 * b * p₀ - a ^ 2 * p₁) (10 * a ^ 2 * c + 2 * a * p₀ + 8 * b * p₁ - a ^ 2 * p₂)
    (-40 * b * c + 2 * a * p₁ + 8 * b * p₂) (-10 * a * c - p₀ + 2 * a * p₂) (-p₁) (-2 * c - p₂) 0 0 0 0 0 0 0 0 0
    (by clear hp dN6 d; unfold_fn; linear_combination e)
  exact hc (cancel h2 h3 ha hb 4 0 2 0 (by linear_combination -e2 - 2 * a * e4 - 8 * b * e5 - 3 * a ^ 2 * e6))

theorem nu_ne_sq' {c k : K} {s : Fn a b} (e : ι c * ν = ι k * s ^ 2) : c = 0 := by
  by_contra hc
  obtain ⟨p, q, rfl⟩ := exists_parts s
  obtain ⟨e₀, e₁⟩ := parts_eq_zero (a := a) (b := b) (p := C c * dN a b - C k * (p ^ 2 + q ^ 2 * (X ^ 3 + C a * X + C b)))
    (q := -(C k * (2 * p * q))) (by
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, ofX_C, ofX_X]
      have := fnY_sq (a := a) (b := b)
      simp only [map_add, map_mul, map_pow, ofX_C, ofX_X] at this
      linear_combination e + ι k * ofX a b q ^ 2 * this)
  have dN6 : (C c * dN a b).natDegree = 6 := by rw [natDegree_C_mul hc, dN]; compute_degree!
  have hk : k ≠ 0 := by rintro rfl; rw [C_0, zero_mul, sub_zero] at e₀; simp [e₀] at dN6
  have two : (2 : K[X]) ≠ 0 := fun h => h2 (C_eq_zero.1 (by rwa [map_ofNat]))
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 e₁)).resolve_left (C_ne_zero.2 hk)) with h | rfl
  · obtain rfl := (mul_eq_zero.1 h).resolve_left two
    exact mul_ne_zero (mul_ne_zero h2 h2) hc (not_n_dvd_nu h2 hΔ ⟨ι k * ofX a b q ^ 2 * n, by
      simp only [map_mul, map_ofNat, map_zero, fnN] at e ⊢; linear_combination 4 * e⟩)
  · have e₂ : C c * dN a b = C k * p ^ 2 := by linear_combination e₀
    rw [e₂, natDegree_C_mul hk, natDegree_pow] at dN6
    obtain ⟨s0, s1, s2, s3, rfl⟩ : ∃ s0 s1 s2 s3, p = C s0 + C s1 * X + C s2 * X ^ 2 + C s3 * X ^ 3 :=
      ⟨p.coeff 0, p.coeff 1, p.coeff 2, p.coeff 3, by
        conv_lhs => rw [as_sum_range_C_mul_X_pow' p (show p.natDegree < 4 by omega)]
        simp [Finset.sum_range_succ]⟩
    have e := congrArg (ofX a b) e₂
    obtain ⟨-, e1, -, e3, e4, e5, e6, -⟩ := coeffs (a := a) (b := b) h2 (c * (2 * a ^ 3 + 16 * b ^ 2) - k * s0 ^ 2)
      (8 * a * b * c - 2 * k * s0 * s1) (10 * a ^ 2 * c - k * (s1 ^ 2 + 2 * s0 * s2))
      (-40 * b * c - 2 * k * (s0 * s3 + s1 * s2)) (-10 * a * c - k * (s2 ^ 2 + 2 * s1 * s3)) (-2 * k * s2 * s3)
      (-2 * c - k * s3 ^ 2) 0 0 0 0 0 0 0 0 0 (by clear e₀ e₁ e₂ dN6; unfold_fn; linear_combination e)
    have h₃ : k * s3 ≠ 0 := fun h0 => mul_ne_zero h2 hc (by linear_combination -e6 - s3 * h0)
    obtain rfl : s2 = 0 := (mul_eq_zero.1 (cancel h2 h3 ha hb 1 0 0 0 (v := k * s3 * s2)
      (by linear_combination -e5))).resolve_left h₃
    exact hc (pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 4 3 1 1 (by
      linear_combination (-10 * a * c) * e3 + (2 * k * s0 * s3) * e4 + 4 * c * e1 - 4 * k * s0 * s1 * e6)))

omit ha hb in
theorem lam_split {c α β α' β' : K} {h : Fn a b} (e : ι c * lam = (ι α * φ + ι β * h) * (ι α' * φ + ι β' * h)) :
    ∃ κ σ τ : K, ι κ * φ ^ 2 + ι σ * φ * h + ι τ * h ^ 2 = ι (c * a) * n ^ 4 :=
  ⟨α * α' - 3 * c, α * β' + α' * β, β * β', by
    rw [lam_eq] at e; simp only [map_add, map_sub, map_mul, map_ofNat]; linear_combination -e⟩

theorem lam_88 {c α β α' β' : K} (e : ι c * lam = (ι α * φ + ι β * (x * f)) * (ι α' * φ + ι β' * (x * f))) : c = 0 := by
  obtain ⟨κ, σ, τ, e⟩ := lam_split h2 h3 hΔ e
  rw [← fnN_sq'] at e
  obtain rfl : κ = 0 := scalar_of_n_dvd h2 hΔ (k := 4) (g := 0) (r := -4 * ι κ * x * l ^ 2 * n + 4 * ι κ * x ^ 2 * n ^ 3
    + ι σ * φ * x * n + ι τ * x ^ 2 * n ^ 3 - ι (c * a) * n ^ 3) (dvd_zero _) (by
      rw [phi_eq] at e ⊢; linear_combination -e)
  have e' : ι σ * φ * x + ι τ * x ^ 2 * f - ι (c * a) * f = 0 := mul_left_cancel₀ (pow_ne_zero 2 (fnN_ne_zero h2)) (by
    rw [← fnN_sq', map_zero] at *; linear_combination e)
  obtain ⟨e0, -⟩ := coeffs (a := a) (b := b) h2 (-4 * c * a * b) (σ * a ^ 2 - 4 * c * a ^ 2) (-8 * b * σ + 4 * b * τ)
    (-2 * a * σ + 4 * a * τ - 4 * c * a) 0 (σ + 4 * τ) 0 0 0 0 0 0 0 0 0 0 (by clear e; unfold_fn; linear_combination e')
  exact cancel h2 h3 ha hb 2 0 1 1 (by linear_combination -e0)

theorem lam_88' {c α β α' β' A B D : K} (hc : c ≠ 0) (e : ι c * lam = (ι α * φ + ι β * (ι A * l ^ 2 + ι B * l * n + ι D * f))
    * (ι α' * φ + ι β' * (ι A * l ^ 2 + ι B * l * n + ι D * f))) : A = 0 ∧ B = 0 := by
  obtain ⟨κ, σ, τ, e⟩ := lam_split h2 h3 hΔ e
  rw [← fnN_sq', phi_eq] at e
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = ι (σ * D + τ * (B ^ 2 + 2 * A * D)) + ι (-4 * κ - 2 * σ * A) * x := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r, r = l * ι B * (2 * ι τ * ι D - 2 * ι σ * x)
    + n * (4 * ι κ * x ^ 2 - 2 * ι σ * ι D * x + ι τ * ι D ^ 2 - ι (c * a)) := ⟨_, rfl⟩
  have e₀ : 0 = l ^ 4 * ι (κ + σ * A + τ * A ^ 2) + n * (l ^ 3 * ι (B * (σ + 2 * τ * A)) + n * (l ^ 2 * r₂ + n * r₃)) := by
    simp only [hr₂, hr₃, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at e ⊢; linear_combination -e
  have z₀ := scalar_of_n_dvd h2 hΔ (dvd_zero _) e₀
  rw [z₀, map_zero, mul_zero, zero_add] at e₀
  replace e₀ := ((mul_eq_zero.1 e₀.symm).resolve_left n0).symm
  rw [scalar_of_n_dvd h2 hΔ (dvd_zero _) e₀, map_zero, mul_zero, zero_add] at e₀
  replace e₀ := (mul_eq_zero.1 e₀.symm).resolve_left n0
  have z₂ : r₂ = 0 := of_n_dvd h2 (of_n_dvd_mul h2 hΔ (k := 2) ⟨-r₃, by linear_combination e₀⟩) (by
    have := pole_add_le (ι (σ * D + τ * (B ^ 2 + 2 * A * D))) (ι (-4 * κ - 2 * σ * A) * x)
    have := pole_mul_le (ι (-4 * κ - 2 * σ * A)) x
    rw [pole_algebraMap] at *
    rw [pole_fnX] at *
    rw [hr₂]; omega)
  rw [z₂, mul_zero, zero_add, hr₃] at e₀
  obtain ⟨-, -, e2, -, -, -, -, -, -, o0, o1, o2, -⟩ := coeffs (a := a) (b := b) h2 (2 * a * B * τ * D) (-2 * a * B * σ)
    (6 * B * τ * D) (-6 * B * σ) 0 0 0 0 0 (τ * D ^ 2 - c * a) (-2 * σ * D) (4 * κ) 0 0 0 0
    (by have := (mul_eq_zero.1 e₀).resolve_left n0; clear e e₀ hr₂ hr₃; unfold_fn; linear_combination this)
  have hτ : τ * D ≠ 0 := fun h0 => mul_ne_zero hc ha (by linear_combination D * h0 - o0)
  have hκ : κ = 0 := cancel h2 h3 ha hb 2 0 0 0 (by linear_combination o2)
  have hσ : σ = 0 := (mul_eq_zero.1 (cancel h2 h3 ha hb 1 0 0 0 (v := σ * D)
    (by linear_combination -o1))).resolve_right (right_ne_zero_of_mul hτ)
  refine ⟨pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (show τ * A ^ 2 = 0 by
    rw [hκ, hσ] at z₀; linear_combination z₀)).resolve_left (left_ne_zero_of_mul hτ)),
    (mul_eq_zero.1 (cancel h2 h3 ha hb 1 1 0 0 (v := B * (τ * D)) (by linear_combination e2))).resolve_right hτ⟩

end NistP.LowerBound.OnCurve
