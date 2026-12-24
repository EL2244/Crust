import NistP.Formulas.LowerBound.ScaledSteps

/-!
# One curve, a scale of positive weight: the flat case

The result is in `NistP.Formulas.LowerBound.CurveSevenScales`.
-/
set_option maxHeartbeats 200000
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
local notation "Pl" => Polynomial (Fn a b)

local macro "unfold_fn" : tactic => `(tactic|
  simp only [fnL, fnF, dX, dN, dL, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero,
    map_one] at *)

namespace Flat'

theorem ι_pol (c : K) : ι c ∈ (ofX a b).range := ⟨C c, ofX_C c⟩
theorem x_pol : x ∈ (ofX a b).range := ⟨X, rfl⟩
theorem l_pol : l ∈ (ofX a b).range := ⟨C 3 * X ^ 2 + C a, by unfold_fn⟩
theorem f_pol : f ∈ (ofX a b).range := ⟨C 4 * (X ^ 3 + C a * X + C b), by unfold_fn⟩
theorem phi_pol : φ ∈ (ofX a b).range := ⟨_, rfl⟩

local macro "pol" : tactic => `(tactic|
  with_reducible repeat' first
    | exact ι_pol _ | exact x_pol | exact l_pol | exact f_pol | exact phi_pol | apply Subring.add_mem
    | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.pow_mem)

theorem of_pole_le_three (h2 : (2 : K) ≠ 0) {t : Fn a b} (h : pole t ≤ 3) : ∃ p q r, t = ι p + ι q * x + ι r * n := by
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq t
  have d := WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis (W' := short a b) p q
  have h' := degree_le_of_natDegree_le h
  rw [d, max_le_iff] at h'
  have dp : p.natDegree ≤ 1 := by
    by_cases h0 : p = 0
    · simp [h0]
    · have k := h'.1
      rw [degree_eq_natDegree h0, two_nsmul] at k
      have : p.natDegree + p.natDegree ≤ 3 := by exact_mod_cast k
      omega
  have dq : q.natDegree = 0 := by
    by_cases h0 : q = 0
    · simp [h0]
    · have k := h'.2
      rw [degree_eq_natDegree h0, two_nsmul] at k
      have : q.natDegree + q.natDegree + 3 ≤ 3 := by exact_mod_cast k
      omega
  refine ⟨p.coeff 0, p.coeff 1, q.coeff 0 / 2, ?_⟩
  have two : ι (q.coeff 0 / 2) * 2 = ι (q.coeff 0) := by
    rw [← map_ofNat (algebraMap K (Fn a b)) 2, ← map_mul, div_mul_cancel₀ _ h2]
  have e : p • (1 : Fn a b) + q • WeierstrassCurve.Affine.CoordinateRing.mk (short a b) (X : K[X][X])
      = ofX a b p + ofX a b q * fnY a b := by simp [Algebra.smul_def, ofX, fnY]
  rw [e]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one dp, eq_C_of_natDegree_eq_zero dq]
  simp only [map_add, map_mul, ofX_C, ofX_X, fnN]
  linear_combination -fnY a b * two

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)

section
include h2

theorem even_odd {E O : Fn a b} (hE : E ∈ (ofX a b).range) (hO : O ∈ (ofX a b).range) (h : E + O * n = 0) :
    E = 0 ∧ O = 0 := by
  obtain ⟨P, rfl⟩ := hE
  obtain ⟨Q, rfl⟩ := hO
  obtain ⟨e, o⟩ := parts_eq_zero (a := a) (b := b) (p := P) (q := C 2 * Q) (by
    rw [fnN] at h; simp only [map_mul, map_ofNat]; linear_combination h)
  exact ⟨by rw [e, map_zero], by rw [(mul_eq_zero.1 o).resolve_left (C_ne_zero.2 h2), map_zero]⟩

theorem phi_64 {c s A D u0 u2 m : K}
    (e : ι c * φ = (ι s * n + (ι A * x * l + ι D * f)) * (ι u0 + ι u2 * x ^ 2 + ι m * n)) : c = 0 := by
  obtain ⟨-, -, -, -, e4, -⟩ := coeffs (a := a) (b := b) h2 (a^2*c - 4*b*D*u0 - 4*b*m*s)
    (-8*b*c - a*A*u0 - 4*a*D*u0 - 4*a*m*s) (-2*a*c - 4*b*D*u2) (-(3*A + 4*D)*u0 - a*(A + 4*D)*u2 - 4*m*s) c
    (-(3*A + 4*D)*u2) 0 0 0 (-s*u0 - 4*b*D*m) (-a*(A + 4*D)*m) (-s*u2) (-(3*A + 4*D)*m) 0 0 0
    (by unfold_fn; linear_combination e + ι m * ι s * fnN_sq (a := a) (b := b))
  exact e4

theorem pole_ge_of_n_dvd {σ : Fn a b} (hσ : σ ≠ 0) (h : n ∣ σ) : 3 ≤ pole σ := by
  by_contra hp
  exact hσ (of_n_dvd h2 h (by omega))

end

include h2 h3 ha hb

theorem phi_55 {c A s t A' s' t' : K}
    (e : ι c * φ = (ι A * l + (ι s + ι t * x) * n) * (ι A' * l + (ι s' + ι t' * x) * n)) : c = 0 := by
  obtain ⟨e0, e1, -, e3, -, e5, -, -, -, -, -, -, o3, -⟩ := coeffs (a := a) (b := b) h2 (a^2*c - a^2*A*A' - 4*b*s*s')
    (-8*b*c - 4*a*s*s' - 4*b*(s*t' + s'*t)) (-2*a*c - 6*a*A*A' - 4*a*(s*t' + s'*t) - 4*b*t*t')
    (-4*s*s' - 4*a*t*t') (c - 9*A*A' - 4*(s*t' + s'*t)) (-4*t*t') 0 0 0 (-a*(A*s' + A'*s)) (-a*(A*t' + A'*t))
    (-3*(A*s' + A'*s)) (-3*(A*t' + A'*t)) 0 0 0
    (by unfold_fn; linear_combination e + (ι s + ι t * x) * (ι s' + ι t' * x) * fnN_sq (a := a) (b := b))
  have k₅ : t * t' = 0 := cancel h2 h3 ha hb 2 0 0 0 (by linear_combination -e5)
  have k₃ : s * s' = 0 := cancel h2 h3 ha hb 2 0 0 0 (by linear_combination -e3 - 4 * a * k₅)
  have k₀ : A * A' - c = 0 := cancel h2 h3 ha hb 0 0 2 0 (by linear_combination -e0 - 4 * b * k₃)
  have o : A * t' + A' * t = 0 := cancel h2 h3 ha hb 0 1 0 0 (by linear_combination -o3)
  by_contra hc
  have hA : A * A' ≠ 0 := fun h => hc (by linear_combination h - k₀)
  obtain rfl : t' = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (show A * t' ^ 2 = 0 by
    linear_combination t' * o - A' * k₅)).resolve_left (left_ne_zero_of_mul hA))
  obtain rfl : t = 0 := (mul_eq_zero.1 (show A' * t = 0 by linear_combination o)).resolve_left (right_ne_zero_of_mul hA)
  exact hc (cancel h2 h3 ha hb 3 0 0 1 (by linear_combination -e1 - 4 * a * k₃))

theorem phi_82 {c s A p q : K} (e : ι c * φ = (ι s * f + ι A * l ^ 2) * (ι p + ι q * x)) : c = 0 := by
  obtain ⟨e0, e1, -, e3, -, e5, -⟩ := coeffs (a := a) (b := b) h2 (a^2*c - p*(4*b*s + a^2*A))
    (-8*b*c - 4*a*s*p - q*(4*b*s + a^2*A)) (-2*a*c - 6*a*A*p - 4*a*s*q) (-4*s*p - 6*a*A*q) (c - 9*A*p - 4*s*q)
    (-9*A*q) 0 0 0 0 0 0 0 0 0 0 (by unfold_fn; linear_combination e)
  have k₅ : A * q = 0 := cancel h2 h3 ha hb 0 2 0 0 (by linear_combination -e5)
  have k₃ : s * p = 0 := cancel h2 h3 ha hb 2 0 0 0 (by linear_combination -e3 - 6 * a * k₅)
  have k₀ : A * p - c = 0 := cancel h2 h3 ha hb 0 0 2 0 (by linear_combination -e0 - 4 * b * k₃)
  have k₁ : s * q + 2 * c = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination -e1 - 4 * a * k₃ - a ^ 2 * k₅)
  exact pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 1 0 0 0 (by
    linear_combination c * k₁ + s * q * k₀ - s * p * k₅))

theorem phi_66e {c p q A D A' D' : K} (hσ : ι p + ι q * x ≠ 0)
    (e : ι c * (φ * (ι p + ι q * x) ^ 2) = (ι A * x * l + ι D * f) * (ι A' * x * l + ι D' * f)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, -⟩ := coeffs (a := a) (b := b) h2 (a^2*c*p^2 - 16*b^2*D*D')
    (c*(2*a^2*p*q - 8*b*p^2) - 4*a*b*((A + 4*D)*D' + (A' + 4*D')*D))
    (c*(a^2*q^2 - 16*b*p*q - 2*a*p^2) - a^2*(A + 4*D)*(A' + 4*D'))
    (c*(-8*b*q^2 - 4*a*p*q) - 4*b*((3*A + 4*D)*D' + (3*A' + 4*D')*D))
    (c*(p^2 - 2*a*q^2) - a*((3*A + 4*D)*(A' + 4*D') + (3*A' + 4*D')*(A + 4*D))) (2*c*p*q)
    (c*q^2 - (3*A + 4*D)*(3*A' + 4*D')) 0 0 0 0 0 0 0 0 0 (by clear hσ; unfold_fn; linear_combination e)
  by_contra hc
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (cancel h2 h3 ha hb 1 0 0 0 (v := c * (p * q))
    (by linear_combination e5))).resolve_left hc) with rfl | rfl
  · have hq : c * q ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 (by rintro rfl; simp at hσ))
    have k₀ : D * D' = 0 := cancel h2 h3 ha hb 4 0 0 2 (by linear_combination -e0)
    have k₁ : A * D' + A' * D = 0 := cancel h2 h3 ha hb 2 0 1 1 (by linear_combination -e1 - 32 * a * b * k₀)
    exact hq (cancel h2 h3 ha hb 3 0 0 1 (by linear_combination -e3 - 12 * b * k₁ - 32 * b * k₀))
  · have hp : c * p ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 (by rintro rfl; simp at hσ))
    have hD : D * D' ≠ 0 := fun h => hp (cancel h2 h3 ha hb 0 0 2 0 (by linear_combination e0 + 16 * b ^ 2 * h))
    have k₃ : (3 * A + 4 * D) * D' + (3 * A' + 4 * D') * D = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination -e3)
    have k₆ : (3 * A + 4 * D) * (3 * A' + 4 * D') = 0 := by linear_combination -e6
    have z : 3 * A + 4 * D = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (show D' * (3 * A + 4 * D) ^ 2 = 0 by
      linear_combination (3 * A + 4 * D) * k₃ - D * k₆)).resolve_left (right_ne_zero_of_mul hD))
    have z' : 3 * A' + 4 * D' = 0 := (mul_eq_zero.1 (show D * (3 * A' + 4 * D') = 0 by
      linear_combination k₃ - D' * z)).resolve_left (left_ne_zero_of_mul hD)
    exact hp (by linear_combination e4 + a * (A' + 4 * D') * z + a * (A + 4 * D) * z')

include hf

theorem n_dvd_of_phi {c : K} (hc : c ≠ 0) {σ : Fn a b} {k : ℕ} (h : n ∣ ι c * (φ * σ ^ k)) : n ∣ σ := by
  rw [← mul_assoc] at h
  refine (prime_n h2 h3 ha hb hf).dvd_of_dvd_pow (((prime_n h2 h3 ha hb hf).dvd_or_dvd h).resolve_left fun h' => hc ?_)
  exact not_n_dvd_phi h2 (disc_ne h2 ha hf) (k := 0) (by simpa using h')

theorem n_dvd_of_nu {c : K} (hc : c ≠ 0) {σ : Fn a b} {k : ℕ} (h : n ∣ ι c * (ν * σ ^ k)) : n ∣ σ := by
  rw [← mul_assoc] at h
  exact (prime_n h2 h3 ha hb hf).dvd_of_dvd_pow (((prime_n h2 h3 ha hb hf).dvd_or_dvd h).resolve_left fun h' =>
    hc (not_n_dvd_nu h2 (disc_ne h2 ha hf) h'))

theorem not_l_dvd {c : K} (hc : c ≠ 0) {σ : Fn a b} (hσ : σ ≠ 0) (hp : pole σ ≤ 3) : ¬l ∣ ι c * (φ * σ ^ 2) := fun h => by
  have u : IsUnit (ι c) := (Ne.isUnit hc).map _
  have d := l_dvd_of_dvd_pow h2 h3 ha hb hf ((coprime_l_phi h2 h3 ha hb hf).dvd_of_dvd_mul_left (u.dvd_mul_left.1 h))
  obtain ⟨r, rfl⟩ := d
  rw [pole_mul (left_ne_zero_of_mul hσ) (right_ne_zero_of_mul hσ), pole_fnL h3] at hp
  omega

theorem phi_66 {c p q α A D α' A' D' : K} (hσ : ι p + ι q * x ≠ 0) (hp : pole (ι p + ι q * x) ≤ 2)
    (e : ι c * (φ * (ι p + ι q * x) ^ 2) = (n * (ι p + ι q * x) * ι α + (ι A * x * l + ι D * f))
      * (n * (ι p + ι q * x) * ι α' + (ι A' * x * l + ι D' * f))) : c = 0 := by
  by_contra hc
  generalize hs : ι p + ι q * x = σ at e hp
  have ms : σ ∈ (ofX a b).range := by rw [← hs]; pol
  have no : ¬n ∣ σ := fun h => by have := pole_ge_of_n_dvd h2 (hs ▸ hσ) h; omega
  generalize hh : ι A * x * l + ι D * f = h at e
  generalize hh' : ι A' * x * l + ι D' * f = h' at e
  have mh : h ∈ (ofX a b).range := by rw [← hh]; pol
  have mh' : h' ∈ (ofX a b).range := by rw [← hh']; pol
  obtain ⟨-, o⟩ := even_odd h2 (E := h * h' + ι α * ι α' * f * σ ^ 2 - ι c * (φ * σ ^ 2))
    (O := σ * (ι α * h' + ι α' * h)) (sub_mem (add_mem (mul_mem mh mh') (mul_mem (by pol) (pow_mem ms 2)))
      (mul_mem (ι_pol _) (mul_mem phi_pol (pow_mem ms 2))))
    (mul_mem ms (add_mem (mul_mem (ι_pol _) mh') (mul_mem (ι_pol _) mh)))
    (by rw [← fnN_sq']; linear_combination -e)
  replace o := (mul_eq_zero.1 o).resolve_left (hs ▸ hσ)
  by_cases hα : α = 0 ∧ α' = 0
  · rw [hα.1, hα.2, map_zero, mul_zero, zero_add, zero_add, ← hh, ← hh', ← hs] at e
    exact hc (phi_66e h2 h3 ha hb hσ e)
  wlog h₁ : α ≠ 0 generalizing α α' h h' A D A' D'
  · exact this h' hh' h hh (by rw [e]; ring) mh' mh (by linear_combination o) (fun k => hα k.symm)
      fun k => hα ⟨not_not.1 h₁, k⟩
  obtain ⟨σ', -, e', -⟩ := quadratic_form h2 h3 ha hb hf (hs ▸ hσ) (mul_ne_zero h₁ hc) (σ := σ) (h := h)
    (A := α * α * α') (B := 0) (C := -α') (by
      simp only [map_mul, map_neg, map_zero]; linear_combination ι α * e + (n * σ * ι α + h) * o)
  exact no ⟨σ', e'⟩

theorem phi_84s {c s A u0 u2 m : K} {σ : Fn a b} (hσ : σ ≠ 0) (hp : pole σ ≤ 2)
    (e : ι c * (φ * σ ^ 2) = (n * σ * (ι s * x) + ι A * l ^ 2) * (ι u0 + ι u2 * x ^ 2 + ι m * n)) : c = 0 := by
  by_contra hc
  obtain ⟨p, q, rfl, -⟩ := of_pole_le_two hp
  obtain ⟨ev, o⟩ := even_odd h2 (a := a) (b := b) (E := ι A * l ^ 2 * (ι u0 + ι u2 * x ^ 2)
      + (ι p + ι q * x) * (ι s * x) * ι m * f - ι c * (φ * (ι p + ι q * x) ^ 2))
    (O := (ι p + ι q * x) * (ι s * x) * (ι u0 + ι u2 * x ^ 2) + ι A * ι m * l ^ 2) (by pol) (by pol)
    (by rw [← fnN_sq']; linear_combination -e)
  have k : A * m = 0 := by
    have : x ∣ ι (A * m) * l ^ 2 := ⟨-((ι p + ι q * x) * ι s * (ι u0 + ι u2 * x ^ 2)), by
      rw [map_mul]; linear_combination o⟩
    obtain ⟨r, hr⟩ := (cpow (coprime_l_x h2 h3 ha hb hf).symm 2).dvd_of_dvd_mul_right this
    by_contra h0
    have n0 : x * r ≠ 0 := hr ▸ (map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 h0
    have := pole_mul (left_ne_zero_of_mul n0) (right_ne_zero_of_mul n0)
    rw [← hr, pole_algebraMap, pole_fnX] at this
    omega
  rcases mul_eq_zero.1 k with rfl | rfl
  · have := pole_ge_of_n_dvd h2 hσ (n_dvd_of_phi h2 h3 ha hb hf hc (k := 2) (by
      rw [e, map_zero, zero_mul, add_zero]; exact ((dvd_mul_right _ _).mul_right _).mul_right _))
    omega
  · exact not_l_dvd h2 h3 ha hb hf hc hσ (by omega) ⟨ι A * l * (ι u0 + ι u2 * x ^ 2), by
      rw [map_zero] at ev; linear_combination -ev⟩

theorem phi_86s {c s A A' D' : K} {σ : Fn a b} (hσ : σ ≠ 0) (hp : pole σ ≤ 3)
    (e : ι c * (φ * σ ^ 2) = (n * σ * ι s + ι A * l ^ 2) * (ι A' * x * l + ι D' * f)) : c = 0 := by
  by_contra hc
  have cubic : ∀ {k B D : K}, ι k * φ = ι B * x * l + ι D * f → k = 0 := fun {k B D} h =>
    phi_64 h2 (a := a) (b := b) (s := 0) (A := B) (D := D) (u0 := 1) (u2 := 0) (m := 0) (by rw [h]; simp)
  obtain ⟨p, q, r, rfl⟩ := of_pole_le_three h2 hp
  obtain ⟨ev, o⟩ := even_odd h2 (a := a) (b := b) (E := (ι s * ι r * f + ι A * l ^ 2) * (ι A' * x * l + ι D' * f)
      - ι c * (φ * ((ι p + ι q * x) ^ 2 + ι r ^ 2 * f)))
    (O := (ι p + ι q * x) * (ι s * (ι A' * x * l + ι D' * f) - ι c * ι r * φ - ι c * ι r * φ)) (by pol) (by pol)
    (by rw [← fnN_sq'] at e ⊢; linear_combination -e)
  rcases mul_eq_zero.1 o with z | z
  · rw [z, zero_add] at hσ
    rw [z] at ev
    have hr : c * r ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 (by rintro rfl; simp at hσ))
    have f0 : f ≠ 0 := fnN_sq' (a := a) (b := b) ▸ pow_ne_zero 2 (fnN_ne_zero h2)
    have k : A * A' = 0 := by
      have : n ∣ l ^ 3 * (ι (A * A') * x) := ⟨n * (ι c * φ * ι r ^ 2 - ι s * ι r * (ι A' * x * l + ι D' * f)
        - ι A * l ^ 2 * ι D'), by rw [map_mul, ← fnN_sq'] at *; linear_combination ev⟩
      have z := of_n_dvd h2 (of_n_dvd_mul h2 (disc_ne h2 ha hf) this) (by
        have := pole_mul_le (ι (A * A')) x
        rw [pole_algebraMap, pole_fnX] at this; omega)
      exact scalar_eq_zero (fun h => by have := pole_fnX (a := a) (b := b); rw [h, pole_zero] at this; omega) z
    rcases mul_eq_zero.1 k with rfl | rfl
    · exact hr (cubic (B := s * r * A') (D := s * r * D') (mul_left_cancel₀ f0 (by
        simp only [map_mul, map_pow, map_zero] at ev ⊢; linear_combination -ev)))
    · refine hr (phi_notMem' h2 h3 ha hb (a := a) (b := b) ?_)
      rw [show ι (c * r ^ 2) * φ = (ι s * ι r * f + ι A * l ^ 2) * ι D' from mul_left_cancel₀ f0 (by
        simp only [map_mul, map_pow, map_zero] at ev ⊢; linear_combination -ev)]
      exact mul_mem (add_mem (mul_mem (mul_mem (ι_mem _) (ι_mem _)) f_mem) (mul_mem (ι_mem _) (pow_mem l_mem 2))) (ι_mem _)
  · obtain rfl : r = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 (cubic (k := 2 * (c * r)) (B := s * A') (D := s * D') (by
      simp only [map_mul, map_ofNat]; linear_combination -z))).resolve_left h2)).resolve_left hc
    exact not_l_dvd h2 h3 ha hb hf hc hσ hp ⟨ι A * l * (ι A' * x * l + ι D' * f), by
      rw [map_zero] at ev ⊢; linear_combination -ev⟩

end Flat'

open Flat'

/-- The parts of sums of products of `1, Z, X, N, L`. -/
theorem parts0 {y : Pl} (h : y ∈ Low0 a b * Low0 a b) : y ∈ Low a b * Low a b ∧ y.natDegree ≤ 8 ∧
    (∃ s t : K, y.coeff 5 = ι s * l + ι t * x * n) ∧ (∃ s t : K, y.coeff 6 = ι s * x * l + ι t * f) ∧
    (∃ s : K, y.coeff 7 = ι s * (n * l)) ∧ ∃ s : K, y.coeff 8 = ι s * l ^ 2 := by
  obtain ⟨d, -, ⟨s5, _, t5, e5⟩, ⟨s6, _, t6, e6⟩, ⟨s7, _, e7⟩, s8, _, _, e8⟩ :=
    quad_of_mem (m := 0) (V := Low0 a b) (fun _ h => h) h
  have le : Low0 a b ≤ Low a b := fun _ h => Low0.low h
  exact ⟨mul_le_mul' le le h, d, ⟨s5, t5, by simpa using e5⟩,
    ⟨s6, t6, by simpa using e6⟩, ⟨s7, by simpa [mul_assoc] using e7⟩, s8, by simpa using e8⟩

theorem mono_low0 {A : Pl} (h : A ∈ Low0 a b) (j : ℕ) : ∃ (c : K) (i k e : ℕ), A.coeff j = ι c * x ^ i * n ^ k * l ^ e := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  rcases Nat.lt_or_ge 4 j with hj | hj
  · exact ⟨0, 0, 0, 0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  interval_cases j
  exacts [⟨c0, 0, 0, 0, by simp [e0]⟩, ⟨c1, 0, 0, 0, by simp [e1]⟩, ⟨c2, 1, 0, 0, by simp [e2]⟩,
    ⟨c3, 0, 1, 0, by simp [e3]⟩, ⟨c4, 0, 0, 1, by simp [e4]⟩]

theorem form_of_mem {s y : Pl} (h : y ∈ Gift s * Gift s) : ∃ c : K, ∃ A ∈ Low0 a b, ∃ B ∈ Low0 a b * Low0 a b,
    y = c • (C n * s) ^ 2 + ((C n * s) * A + B) := by
  obtain ⟨q, hq, v, hv, c, e⟩ := mem_sq_step (K := K) (R := Pl) (V := Low0 a b) (w := C n * s) h
  exact ⟨c, v, hv, q, hq, by rw [e]; ring⟩

theorem pole_scalar {c : K} (hc : c ≠ 0) {t : Fn a b} (ht : t ≠ 0) : pole (ι c * t) = pole t := by
  rw [pole_mul ((map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc) ht, pole_algebraMap, zero_add]

theorem x_ne_zero : x ≠ 0 := fun h => by have := pole_fnX (a := a) (b := b); rw [h, pole_zero] at this; omega

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
variable {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree)
  (hm : InCone (C (fnN a b) * s))
include h2 h3 ha hb hf

theorem no_cancel {y : Pl} (h : y ∈ Low0 a b * Low0 a b) {d : ℕ} (hd : 5 ≤ d) (hn : n ∣ y.coeff d)
    (hl : pole (y.coeff d) < d) : y.coeff d = 0 := by
  obtain ⟨-, d8, ⟨s5, t5, e5⟩, ⟨s6, t6, e6⟩, ⟨s7, e7⟩, s8, e8⟩ := parts0 h
  have hΔ := disc_ne h2 ha hf
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have l0 : l ≠ 0 := fun h => by have := pole_fnL (a := a) (b := b) h3; rw [h, pole_zero] at this; omega
  have fin : ∀ {c : K} {t : Fn a b}, t ≠ 0 → pole (ι c * t) < pole t → ι c * t = 0 := fun {c t} ht h => by
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul]
    · rw [pole_scalar hc ht] at h; omega
  rcases Nat.lt_or_ge 8 d with hi | hi
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases d
  · rw [e5] at hn hl ⊢
    obtain rfl : s5 = 0 := scalar_of_n_dvd h2 hΔ (k := 1) (r := ι t5 * x) hn (by ring)
    rw [map_zero, zero_mul, zero_add, mul_assoc] at hl ⊢
    exact fin (mul_ne_zero x_ne_zero n0) (by rwa [pole_mul x_ne_zero n0, pole_fnX, pole_fnN h2])
  · rw [e6] at hn hl ⊢
    have z : ι s6 * x = 0 := of_n_dvd h2 (of_n_dvd_mul h2 hΔ (k := 1) (by
      rw [← fnN_sq'] at hn
      simpa [mul_comm] using (dvd_add_left ((dvd_pow_self n two_ne_zero).mul_left _)).1 hn)) (by
        have := pole_mul_le (ι s6) x
        rw [pole_algebraMap, pole_fnX] at this; omega)
    rw [z, zero_mul, zero_add, ← fnN_sq'] at hl ⊢
    exact fin (pow_ne_zero 2 n0) (by rwa [pole_pow, pole_fnN h2])
  · rw [e7] at hl ⊢
    exact fin (mul_ne_zero n0 l0) (by rwa [pole_mul n0 l0, pole_fnN h2, pole_fnL h3])
  · rw [e8] at hn ⊢
    rw [scalar_of_n_dvd h2 hΔ (c := s8) (k := 2) (r := 0) hn (by ring), map_zero, zero_mul]

include hδ hp

theorem top_form {y : Pl} (h : y ∈ Gift s * Gift s) : y.natDegree ≤ 2 * s.natDegree ∧
    (∃ c : K, y.coeff (2 * s.natDegree) = ι c * (n * s.leadingCoeff) ^ 2) ∧
    (y.natDegree < 2 * s.natDegree → ∃ A ∈ Low0 a b, ∃ B ∈ Low0 a b * Low0 a b,
      (s.natDegree ≤ y.natDegree → y.leadingCoeff = n * s.leadingCoeff * A.coeff (y.natDegree - s.natDegree)
        + B.coeff y.natDegree) ∧ (y.natDegree < s.natDegree → y = B)) := by
  obtain ⟨c, A, hA, B, hB, rfl⟩ := form_of_mem h
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have s0 : s ≠ 0 := by rintro rfl; simp at hδ
  have σ0 := leadingCoeff_ne_zero.2 s0
  have dm : (C n * s).natDegree = s.natDegree := natDegree_C_mul n0
  have em : (C n * s).coeff s.natDegree = n * s.leadingCoeff := by rw [coeff_C_mul, coeff_natDegree]
  have dB := (parts0 hB).2.1
  have dA := hA.1
  have d₁ : (C n * s * A + B).natDegree < 2 * s.natDegree := by
    have := natDegree_mul_le (p := C n * s) (q := A)
    have := natDegree_add_le (C n * s * A) B
    omega
  have d₂ : (c • (C n * s) ^ 2).natDegree ≤ 2 * s.natDegree :=
    (natDegree_smul_le _ _).trans (natDegree_pow_le.trans (by omega))
  have e₂ : (c • (C n * s) ^ 2 + (C n * s * A + B)).coeff (2 * s.natDegree) = ι c * (n * s.leadingCoeff) ^ 2 := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt d₁, add_zero, coeff_smul', coeff_pow_of_natDegree_le dm.le, em]
  refine ⟨(natDegree_add_le _ _).trans (max_le d₂ d₁.le), ⟨c, e₂⟩, fun lt => ⟨A, hA, B, hB, ?_⟩⟩
  rw [coeff_eq_zero_of_natDegree_lt lt] at e₂
  obtain rfl := scalar_eq_zero (pow_ne_zero 2 (mul_ne_zero n0 σ0)) e₂.symm
  rw [zero_smul, zero_add] at lt ⊢
  have co : ∀ j, A.natDegree ≤ j → (C n * s * A + B).coeff (s.natDegree + j)
      = n * s.leadingCoeff * A.coeff j + B.coeff (s.natDegree + j) := fun j hj => by
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le dm.le hj, em]
  by_cases A0 : A = 0
  · subst A0; exact ⟨fun _ => by simp, fun _ => by simp⟩
  have ge : s.natDegree + A.natDegree ≤ (C n * s * A + B).natDegree := le_natDegree_of_ne_zero fun h0 => by
    rw [co _ le_rfl] at h0
    have e : B.coeff (s.natDegree + A.natDegree) = n * -(s.leadingCoeff * A.coeff A.natDegree) := by
      linear_combination h0
    have ne : n * -(s.leadingCoeff * A.coeff A.natDegree) ≠ 0 :=
      mul_ne_zero n0 (neg_ne_zero.2 (mul_ne_zero σ0 (leadingCoeff_ne_zero.2 A0)))
    refine ne (e ▸ no_cancel h2 h3 ha hb hf hB (by omega) ⟨_, e⟩ ?_)
    have p₁ := pole_mul_le n (-(s.leadingCoeff * A.coeff A.natDegree))
    have p₂ := pole_smul_le (-1 : K) (s.leadingCoeff * A.coeff A.natDegree)
    have p₃ := pole_mul_le s.leadingCoeff (A.coeff A.natDegree)
    have p₄ := Low.cone h2 h3 (Low0.low hA) A.natDegree
    rw [neg_one_smul] at p₂
    rw [pole_fnN h2] at p₁
    rw [e]; omega
  refine ⟨fun le => ?_, fun h => by omega⟩
  have := co ((C n * s * A + B).natDegree - s.natDegree) (by omega)
  rwa [Nat.add_sub_cancel' le] at this

/-- The top form of a target is no product of two top forms of sums of products. -/
theorem flat_product {u v : Pl} (hu : u ∈ Gift s * Gift s) (hv : v ∈ Gift s * Gift s) (v₁ : 1 ≤ v.natDegree)
    (le : v.natDegree ≤ u.natDegree) (h : HighS s (u * v)) : False := by
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have σ0 : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  have v0 : v ≠ 0 := by rintro rfl; simp at v₁
  have u0 : u ≠ 0 := by rintro rfl; simp at le; omega
  have lu := leadingCoeff_ne_zero.2 u0
  have lv := leadingCoeff_ne_zero.2 v0
  obtain ⟨du, ⟨cu, eu⟩, ku⟩ := top_form h2 h3 ha hb hf hδ hp hu
  obtain ⟨dv, ⟨cv, ev⟩, kv⟩ := top_form h2 h3 ha hb hf hδ hp hv
  have ge3 := pole_ge_of_n_dvd h2 σ0
  unfold HighS at h
  rw [natDegree_mul u0 v0, leadingCoeff_mul] at h
  generalize s.leadingCoeff = σ at *
  generalize s.natDegree = δ at *
  have big : ∀ {y A B : Pl} {d : ℕ}, B ∈ Low0 a b * Low0 a b → 8 < d → n * σ * A.coeff (d - δ) + B.coeff d
      = n * σ * A.coeff (d - δ) := fun hB hd => by
    rw [coeff_eq_zero_of_natDegree_lt ((parts0 hB).2.1.trans_lt hd), add_zero]
  have mon : ∀ {A : Pl} (j : ℕ), A ∈ Low0 a b → Mon σ δ δ (n * σ * A.coeff j) := fun j hA => by
    obtain ⟨c, i, k, e, h⟩ := mono_low0 hA j
    exact ⟨c, i, k + 1, e, 1, by omega, by rw [h]; ring⟩
  rcases h with ⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩
  rotate_left 2
  · rw [lc_eq (by omega : u.natDegree = 2 * δ), lc_eq (by omega : v.natDegree = 2 * δ), eu, ev] at e
    exact hc (not_mon_lam h2 h3 ha hb hf σ0 (δ := δ) (by omega) ⟨cu * cv, 0, 4, 0, 4, le_rfl, by
      rw [← e, map_mul]; ring⟩)
  rotate_left
  · -- the top of `N'`
    obtain ⟨Av, hAv, Bv, hBv, fv, -⟩ := kv (by omega)
    replace fv := fv (by omega)
    rcases du.eq_or_lt with du | du
    · rw [lc_eq du, eu, fv] at e
      rcases Nat.lt_or_ge 8 v.natDegree with hi | lo
      · rw [big (y := v) hBv hi] at e
        refine hc (not_mon_nu h2 h3 ha hb hf σ0 (δ := δ) (by omega) ?_)
        rw [← e, show 3 * δ = 2 * δ + δ by ring]
        exact Mon.mul ⟨cu, 0, 2, 0, 2, le_rfl, by ring⟩ (mon _ hAv)
      · obtain ⟨k, rfl⟩ := eq_smul_n h2 h3 ha hb hf (n_dvd_of_nu h2 h3 ha hb hf hc (k := 3)
          (e ▸ (((dvd_mul_right n σ).pow two_ne_zero).mul_left _).mul_right _)) (by omega)
        have hk : k ≠ 0 := by rintro rfl; simp at σ0
        exact mul_ne_zero hc (pow_ne_zero 3 hk) (not_n_dvd_nu h2 (disc_ne h2 ha hf)
          ⟨ι cu * ι k ^ 2 * (n * (ι k * n) * Av.coeff (v.natDegree - δ) + Bv.coeff v.natDegree),
            mul_left_cancel₀ (pow_ne_zero 3 n0) (by simp only [map_mul, map_pow]; linear_combination -e)⟩)
    obtain ⟨Au, hAu, Bu, hBu, fu, -⟩ := ku du
    replace fu := fu (by omega)
    rcases Nat.lt_or_ge 8 u.natDegree with hi | lo
    · rw [big (y := u) hBu hi] at fu
      have := ge3 (n_dvd_of_nu h2 h3 ha hb hf hc (k := 3)
        (e ▸ fu ▸ ((dvd_mul_right n σ).mul_right _).mul_right _))
      have j4 : u.natDegree - δ ≤ 4 := by
        by_contra hj
        exact lu (by rw [fu, coeff_eq_zero_of_natDegree_lt (hAu.1.trans_lt (by omega)), mul_zero])
      rw [big (y := v) hBv (by omega)] at fv
      refine hc (not_mon_nu h2 h3 ha hb hf σ0 (δ := δ) (by omega) ?_)
      obtain ⟨k, i, j, r, t, ht, e'⟩ := (mon (u.natDegree - δ) hAu).mul (mon (v.natDegree - δ) hAv)
      exact ⟨k, i, j, r, t, by omega, by rw [← e, fu, fv, e']⟩
    · obtain ⟨-, -, -, -, ⟨s7, e7⟩, -⟩ := parts0 hBv
      rw [show v.natDegree = 7 by omega, e7] at fv
      have := ge3 (n_dvd_of_nu h2 h3 ha hb hf hc (k := 3) (e ▸ fv ▸ (dvd_add ((dvd_mul_right n σ).mul_right _)
        ((dvd_mul_right n l).mul_left _)).mul_left _))
      omega
  -- the top of `X'`
  obtain ⟨Au, hAu, Bu, hBu, fu, -⟩ := ku (by omega)
  replace fu := fu (by omega)
  obtain ⟨Av, hAv, Bv, hBv, fv, gv⟩ := kv (by omega)
  obtain ⟨-, -, ⟨s5, t5, e5⟩, ⟨s6, t6, e6⟩, ⟨s7, e7⟩, s8, e8⟩ := parts0 hBu
  obtain ⟨lowv, d8, ⟨r5, q5, f5⟩, ⟨r6, q6, f6⟩, ⟨r7, f7⟩, r8, f8⟩ := parts0 hBv
  have const : δ = 5 → ∃ k : K, k ≠ 0 ∧ σ = ι k := fun h5 => by
    obtain ⟨p, q, e, z⟩ := of_pole_le_two (t := σ) (by omega)
    rw [z (by omega), map_zero, zero_mul, add_zero] at e
    exact ⟨p, fun h0 => σ0 (by rw [e, h0, map_zero]), e⟩
  obtain ⟨-, α0, α1, α2, α3, -, -, a0, a1, a2, a3, -⟩ := id hAu
  rcases (by omega : u.natDegree = δ ∧ v.natDegree = δ ∨ δ < u.natDegree ∧ v.natDegree < δ) with ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩
  · replace fv := fv (by omega)
    obtain ⟨-, β0, -, -, -, -, -, b0, -⟩ := id hAv
    have quadr : ∀ {h : Fn a b} {s r : K} (i j k : ℕ), h = x ^ i * n ^ j * l ^ k → Bu.coeff δ = ι s * h →
        Bv.coeff δ = ι r * h → False := fun {h s r} i j k eh e₁ e₂ => by
      rw [fu, fv, d₁, d₂, Nat.sub_self, a0, b0, e₁, e₂] at e
      obtain ⟨σ', k', e', e''⟩ := quadratic_form h2 h3 ha hb hf σ0 hc (h := h) (A := α0 * β0) (B := α0 * r + β0 * s)
        (C := s * r) (by rw [← e]; simp only [map_add, map_mul]; ring)
      have hB : α0 * r + β0 * s ≠ 0 := fun h0 => by
        rw [h0, map_zero, zero_mul] at e''
        rcases mul_eq_zero.1 e''.symm with z | z
        · exact σ0 (by
            rw [e', (mul_eq_zero.1 z).resolve_left ((map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc), mul_zero])
        · exact one_ne_zero (phi_notMem h2 h3 ha hb (a := a) (b := b) (c := 1) (k := -k') (by
            rw [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg, z]; exact zero_mem _))
      exact not_dvd_mon h2 h3 ha hb hf k' i j k (eh ▸ ((Ne.isUnit hB).map (algebraMap K (Fn a b))).dvd_mul_left.1
        ⟨ι c * σ', by rw [e'']; ring⟩)
    rcases (by omega : δ = 5 ∨ δ = 6 ∨ δ = 7 ∨ δ = 8 ∨ 8 < δ) with rfl | rfl | rfl | rfl | hi
    · obtain ⟨k, hk, rfl⟩ := const rfl
      rw [fu, fv, d₁, d₂, Nat.sub_self, a0, b0, e5, f5] at e
      exact mul_ne_zero hc (pow_ne_zero 2 hk) (phi_55 h2 h3 ha hb (a := a) (b := b) (A := s5) (s := k * α0) (t := t5)
        (A' := r5) (s' := k * β0) (t' := q5) (by simp only [map_mul, map_pow]; linear_combination -e))
    · obtain ⟨p, q, rfl, -⟩ := of_pole_le_two (t := σ) (by omega)
      rw [fu, fv, d₁, d₂, Nat.sub_self, a0, b0, e6, f6] at e
      exact hc (phi_66 h2 h3 ha hb hf σ0 (by omega) e.symm)
    · exact quadr 0 1 1 (by ring) e7 f7
    · exact quadr 0 0 2 (by ring) e8 f8
    · rw [big (y := u) hBu (by omega)] at fu
      rw [big (y := v) hBv (by omega)] at fv
      refine hc (not_mon_phi h2 h3 ha hb hf σ0 (δ := δ) (k := 0) (by omega) ?_)
      rw [map_zero, zero_mul, sub_zero, ← e, fu, fv, two_mul]
      exact (mon _ hAu).mul (mon _ hAv)
  obtain rfl := gv d₂
  have midv := mid_of_mem h2 h3 lowv
  rcases Nat.lt_or_ge 8 u.natDegree with hi | lo
  · rw [big (y := u) hBu hi] at fu
    obtain ⟨σ', rfl⟩ := n_dvd_of_phi h2 h3 ha hb hf hc (k := 2) (e ▸ fu ▸ ((dvd_mul_right n σ).mul_right _).mul_right _)
    obtain ⟨k, i, j, r, et⟩ := mono_low0 hAu (u.natDegree - δ)
    have hk : k ≠ 0 := by rintro rfl; exact lu (by rw [fu, et]; simp)
    have dv : φ ∣ x ^ i * n ^ j * l ^ r * v.leadingCoeff := ((Ne.isUnit hk).map (algebraMap K (Fn a b))).dvd_mul_left.1
      ⟨ι c * σ', mul_left_cancel₀ (mul_ne_zero n0 σ0) (by rw [fu, et] at e; linear_combination e)⟩
    rcases d8.eq_or_lt with d8 | d8
    · rw [lc_eq d8, f8] at dv lv
      have hr : r8 ≠ 0 := by rintro rfl; simp at lv
      refine not_dvd_mon h2 h3 ha hb hf 0 i j (r + 2) ?_
      rw [map_zero, zero_mul, sub_zero]
      exact ((Ne.isUnit hr).map (algebraMap K (Fn a b))).dvd_mul_left.1 (by convert dv using 1; ring)
    · have cn : IsCoprime φ n := coprime_of_not_n_dvd h2 hf fun h =>
        one_ne_zero (not_n_dvd_phi h2 (disc_ne h2 ha hf) (c := 1) (k := 0) (by simpa using h))
      obtain ⟨t, ht⟩ := (((cpow (coprime_x_phi h2 h3 ha hb hf).symm i).mul_right (cpow cn j)).mul_right
        (cpow (coprime_l_phi h2 h3 ha hb hf).symm r)).dvd_of_dvd_mul_left dv
      have := midv.1 v.natDegree
      rw [coeff_natDegree, ht, pole_mul dX_ne_zero (right_ne_zero_of_mul (ht ▸ lv)), pole_ofX, natDegree_dX] at this
      omega
  by_cases u7 : u.natDegree = 7
  · rw [u7, e7] at fu
    have := ge3 (n_dvd_of_phi h2 h3 ha hb hf hc (k := 2) (e ▸ fu ▸ (dvd_add ((dvd_mul_right n σ).mul_right _)
      ((dvd_mul_right n l).mul_left _)).mul_right _))
    omega
  obtain ⟨u0', u2, m, f4⟩ := midv.2.2
  rcases (by omega : δ = 5 ∧ u.natDegree = 6 ∧ v.natDegree = 4 ∨ δ = 5 ∧ u.natDegree = 8 ∧ v.natDegree = 2 ∨
    δ = 6 ∧ u.natDegree = 8 ∧ v.natDegree = 4 ∨ δ = 7 ∧ u.natDegree = 8 ∧ v.natDegree = 6) with
    ⟨rfl, d₃, d₄⟩ | ⟨rfl, d₃, d₄⟩ | ⟨rfl, d₃, d₄⟩ | ⟨rfl, d₃, d₄⟩ <;> rw [fu, d₃, lc_eq d₄] at e
  · obtain ⟨k, hk, rfl⟩ := const rfl
    rw [a1, e6, f4] at e
    exact mul_ne_zero hc (pow_ne_zero 2 hk) (phi_64 h2 (a := a) (b := b) (s := k * α1) (A := s6) (D := t6) (u0 := u0')
      (u2 := u2) (m := m) (by simp only [map_mul, map_pow]; linear_combination -e))
  · obtain ⟨k, hk, rfl⟩ := const rfl
    obtain ⟨p, q, f2, -⟩ := of_pole_le_two (midv.1 2)
    rw [a3, e8, f2] at e
    exact mul_ne_zero hc (pow_ne_zero 2 hk) (phi_82 h2 h3 ha hb (a := a) (b := b) (s := k * α3) (A := s8) (p := p) (q := q)
      (by simp only [map_mul, map_pow, ← fnN_sq']; linear_combination -e))
  · rw [a2, e8, f4] at e
    exact hc (phi_84s h2 h3 ha hb hf σ0 (by omega) e.symm)
  · rw [a1, e8, f6] at e
    exact hc (phi_86s h2 h3 ha hb hf σ0 (by omega) e.symm)

include hm

theorem not_high_flat {p q u v w : Pl} (hp' : p ∈ Gift s * Gift s) (hq : q ∈ Gift s * Gift s)
    (hu : u ∈ Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q})
    (hv : v ∈ Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q})
    (hw : w ∈ Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q}) (huv : Proper u v) : ¬HighS s (u * v + w) := by
  intro hi
  have sq : ∀ {y : Pl}, y ∈ Gift s → y ∈ Gift s * Gift s := fun hy => by
    simpa using Submodule.mul_mem_mul hy (one_mem_Gift s)
  have all : Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q} ≤ Gift s * Gift s :=
    sup_le (sup_le (fun _ => sq) ((Submodule.span_singleton_le_iff_mem _ _).2 hp'))
      ((Submodule.span_singleton_le_iff_mem _ _).2 hq)
  have dw := (top_form h2 h3 ha hb hf hδ hp (all hw)).1
  have dF : 2 * s.natDegree ≤ (u * v + w).natDegree := by rcases hi with h | h | h <;> omega
  rcases Nat.lt_or_ge w.natDegree (u * v + w).natDegree with lt | ge
  · obtain ⟨u₁, v₁, d, e⟩ := top_of_lt lt huv
    have u0 : u ≠ 0 := by rintro rfl; simp at u₁
    have v0 : v ≠ 0 := by rintro rfl; simp at v₁
    have h : HighS s (u * v) := by
      unfold HighS at hi ⊢
      rwa [natDegree_mul u0 v0, leadingCoeff_mul, d, e]
    rcases le_total v.natDegree u.natDegree with le | le
    · exact flat_product h2 h3 ha hb hf hδ hp (all hu) (all hv) v₁ le h
    · exact flat_product h2 h3 ha hb hf hδ hp (all hv) (all hu) u₁ le (mul_comm u v ▸ h)
  -- an older value has the weight of `Z'²`: the factors lie in a smaller space
  have up : ∀ r : Pl, Gift s * Gift s ≤ (Gift s ⊔ Submodule.span K {r}) * (Gift s ⊔ Submodule.span K {r}) :=
    fun r => mul_le_mul' le_sup_left le_sup_left
  rcases huv with h0 | huv
  · rw [h0, zero_add] at hi
    exact not_high_two_steps h2 h3 ha hb hf hδ hp hm (zero_mem _) (up 0 (all hw)) hi
  have duv : (u * v).natDegree ≤ 2 * s.natDegree := le_of_add dw (by rw [add_comm]; omega)
  have w0 : w.coeff (2 * s.natDegree) ≠ 0 := by
    rw [← lc_eq (by omega)]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at ge; omega)
  have μ0 : (n * s.leadingCoeff) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (fnN_ne_zero h2) (leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)))
  have co : ∀ {p q y : Pl} {cp cq : K}, p.coeff (2 * s.natDegree) = ι cp * (n * s.leadingCoeff) ^ 2 →
      q.coeff (2 * s.natDegree) = ι cq * (n * s.leadingCoeff) ^ 2 →
      y ∈ Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q} → ∃ α β : K, ∃ r ∈ Gift s, y = β • q + (α • p + r) ∧
        y.coeff (2 * s.natDegree) = ι (α * cp + β * cq) * (n * s.leadingCoeff) ^ 2 := fun {p q y cp cq} ep eq hy => by
    obtain ⟨β, y', hy', rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
    obtain ⟨α, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy'
    refine ⟨α, β, r, hr, rfl, ?_⟩
    obtain ⟨c, r', hr', rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hr
    have d₁ := (natDegree_smul_le c (C n * s)).trans (natDegree_C_mul_le n s)
    have d₂ := natDegree_add_le (c • (C n * s)) r'
    have := hr'.1
    rw [coeff_add, coeff_add, coeff_smul', coeff_smul', ep, eq,
      coeff_eq_zero_of_natDegree_lt (by omega : (c • (C n * s) + r').natDegree < 2 * s.natDegree), map_add, map_mul,
      map_mul]
    ring
  obtain ⟨cp, ep⟩ := (top_form h2 h3 ha hb hf hδ hp hp').2.1
  obtain ⟨cq, eq⟩ := (top_form h2 h3 ha hb hf hδ hp hq).2.1
  have hw' := all hw
  clear all
  wlog hc : cp ≠ 0 generalizing p q cp cq
  · rw [sup_right_comm] at hu hv hw
    refine this hq hp' hu hv hw cq eq cp ep fun h0 => w0 ?_
    obtain ⟨α, β, -, -, -, e⟩ := co eq ep hw
    rw [e, h0, not_not.1 hc]; simp
  have small : ∀ {y : Pl}, y ∈ Gift s ⊔ Submodule.span K {p} ⊔ Submodule.span K {q} → y.natDegree < 2 * s.natDegree →
      y ∈ Gift s ⊔ Submodule.span K {q - (cq / cp) • p} := fun {y} hy hd => by
    obtain ⟨α, β, r, hr, rfl, e⟩ := co ep eq hy
    rw [coeff_eq_zero_of_natDegree_lt hd] at e
    have z := scalar_eq_zero μ0 e.symm
    refine (@mem_step K _ Pl _ _ _ _ _).2 ⟨β, r, hr, ?_⟩
    rw [show α = -(β * (cq / cp)) by field_simp; linear_combination z, smul_sub, smul_smul, neg_smul]
    abel
  exact not_high_two_steps h2 h3 ha hb hf hδ hp hm (sub_mem hq (Submodule.smul_mem _ _ hp'))
    (add_mem (Submodule.mul_mem_mul (small hu (by omega)) (small hv (by omega))) (up _ hw')) hi

end NistP.LowerBound.OnCurve
