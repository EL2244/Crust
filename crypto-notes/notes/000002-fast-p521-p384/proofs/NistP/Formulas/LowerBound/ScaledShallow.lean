import NistP.Formulas.LowerBound.ScaledSteps

/-!
# One curve, a scale of positive weight: the shallow case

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

/-- The values of weight at most four whose part of weight four lies in `E`. -/
def Sh (E : Submodule K (Fn a b)) : Submodule K Pl where
  carrier := {r | r ∈ Mid a b ∧ r.natDegree ≤ 4 ∧ r.coeff 4 ∈ E}
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, (natDegree_add_le _ _).trans (max_le h.2.1 h'.2.1), by
    rw [coeff_add]; exact add_mem h.2.2 h'.2.2⟩
  zero_mem' := ⟨zero_mem _, by simp, by simp⟩
  smul_mem' := fun c _ h => ⟨(Mid a b).smul_mem c h.1, (natDegree_smul_le _ _).trans h.2.1, by
    rw [coeff_smul]; exact E.smul_mem c h.2.2⟩

/-- What is used of the top form of such a value. -/
def Small (j : ℕ) (t : Fn a b) : Prop := pole t ≤ j ∧ j ≤ 4 ∧ (j = 4 → t ∈ Ev a b)

theorem Sh.small {E : Submodule K (Fn a b)} {r : Pl} (h : r ∈ Sh E) : Small r.natDegree r.leadingCoeff :=
  ⟨h.1.1 _, h.2.1, fun d => lc_eq d ▸ Mid.ev h.1⟩

theorem small_one : Small 0 (1 : Fn a b) := ⟨by simp [pole], by omega, by omega⟩

section Forms
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
include h2 h3 ha hb

theorem phi_244 {c p q u0 u2 m w0 w2 m1 : K}
    (e : ι c * φ = (ι p + ι q * x) * (ι u0 + ι u2 * x ^ 2 + ι m * n) * (ι w0 + ι w2 * x ^ 2 + ι m1 * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - 4*b*m*m1*p - p*u0*w0) (-4*a*m*m1*p - 8*b*c - 4*b*m*m1*q - q*u0*w0)
    (-2*a*c - 4*a*m*m1*q - p*u0*w2 - p*u2*w0) (-4*m*m1*p - q*u0*w2 - q*u2*w0) (c - 4*m*m1*q - p*u2*w2) (-q*u2*w2) 0 0 0
    (-m*p*w0 - m1*p*u0) (-m*q*w0 - m1*q*u0) (-m*p*w2 - m1*p*u2) (-m*q*w2 - m1*q*u2) 0 0 0
    (by unfold_fn; linear_combination e + ι m * ι m1 * (ι p + ι q * x) * fnN_sq (a := a) (b := b))
  by_cases hq : q = 0
  · subst hq
    exact cancel h2 h3 ha hb 3 0 0 1 (by linear_combination a * e3 - e1)
  by_contra hc
  have k₅ : u2 * w2 = 0 := mul_left_cancel₀ hq (by linear_combination -e5)
  have k₃ : m * w2 + m1 * u2 = 0 := mul_left_cancel₀ hq (by linear_combination -o3)
  have hM : m * m1 ≠ 0 := fun h0 => hc (by linear_combination e4 + 4 * q * h0 + p * k₅)
  obtain rfl : w2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (left_ne_zero_of_mul hM)
    (by linear_combination w2 * k₃ - m1 * k₅))
  obtain rfl : u2 = 0 := mul_left_cancel₀ (right_ne_zero_of_mul hM) (by linear_combination k₃)
  obtain rfl : p = 0 := mul_left_cancel₀ hM (cancel h2 h3 ha hb 2 0 0 0 (v := m * m1 * p)
    (by linear_combination -e3) |>.trans (mul_zero _).symm)
  exact hc (cancel h2 h3 ha hb 0 0 2 0 (by linear_combination e0))

theorem phi_334 {c be mu be1 mu1 u0 u2 m : K}
    (e : ι c * φ = (ι be * x + ι mu * n) * (ι be1 * x + ι mu1 * n) * (ι u0 + ι u2 * x ^ 2 + ι m * n)) : c = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c - 4*b*mu*mu1*u0) (-4*a*mu*mu1*u0 - 4*b*be*m*mu1 - 4*b*be1*m*mu - 8*b*c)
    (-4*a*be*m*mu1 - 4*a*be1*m*mu - 2*a*c - 4*b*mu*mu1*u2 - be*be1*u0) (-4*a*mu*mu1*u2 - 4*mu*mu1*u0)
    (-be*be1*u2 - 4*be*m*mu1 - 4*be1*m*mu + c) (-4*mu*mu1*u2) 0 0 0 (-4*b*m*mu*mu1)
    (-4*a*m*mu*mu1 - be*mu1*u0 - be1*mu*u0) (-be*be1*m) (-be*mu1*u2 - be1*mu*u2 - 4*m*mu*mu1) 0 0 0
    (by
      unfold_fn
      linear_combination e + (ι be * ι m * ι mu1 * x + ι be1 * ι m * ι mu * x + ι m * ι mu * ι mu1 * n
        + ι mu * ι mu1 * ι u0 + ι mu * ι mu1 * ι u2 * x ^ 2) * fnN_sq (a := a) (b := b))
  exact cancel h2 h3 ha hb 0 0 2 0 (by linear_combination e0 - b * e3 + a * b * e5)

theorem phi_sq_even {c p q s0 s2 s4 s6 : K}
    (e : ι c * (φ * (ι p + ι q * x) ^ 2) = ι s0 + ι s2 * x ^ 2 + ι s4 * x ^ 4 + ι s6 * x ^ 6) :
    c * p ^ 2 = 0 ∧ c * q ^ 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a^2*c*p^2 - s0) (2*a^2*c*p*q - 8*b*c*p^2) (a^2*c*q^2 - 2*a*c*p^2 - 16*b*c*p*q - s2) (-4*a*c*p*q - 8*b*c*q^2)
    (-2*a*c*q^2 + c*p^2 - s4) (2*c*p*q) (c*q^2 - s6) 0 0 0 0 0 0 0 0 0 (by unfold_fn; linear_combination e)
  exact ⟨cancel h2 h3 ha hb 3 0 0 1 (by linear_combination a ^ 2 * e5 - e1),
    cancel h2 h3 ha hb 3 0 0 1 (by linear_combination -e3 - 2 * a * e5)⟩

theorem phi_sq_ln {c p q A B C D : K}
    (e : ι c * (φ * (ι p + ι q * x) ^ 2) = ι A * l ^ 3 + ι B * l ^ 2 * n + ι C * l * f + ι D * n * f) :
    c * p ^ 2 = 0 ∧ c * q ^ 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-A*a^3 - 4*C*a*b + a^2*c*p^2) (-4*C*a^2 + 2*a^2*c*p*q - 8*b*c*p^2)
    (-9*A*a^2 - 12*C*b + a^2*c*q^2 - 2*a*c*p^2 - 16*b*c*p*q) (-16*C*a - 4*a*c*p*q - 8*b*c*q^2)
    (-27*A*a - 2*a*c*q^2 + c*p^2) (-12*C + 2*c*p*q) (-27*A + c*q^2) 0 0 (-B*a^2 - 4*D*b) (-4*D*a) (-6*B*a) (-4*D) (-9*B)
    0 0 (by unfold_fn; linear_combination e)
  obtain rfl : A = 0 := cancel h2 h3 ha hb 7 3 1 1 (by
    linear_combination a * (-e3 - 2 * a * e5 - 8 * b * e6) - 5 * (e1 - a ^ 2 * e5 + 8 * b * e4 + 16 * a * b * e6))
  exact ⟨by linear_combination e4 + 2 * a * e6, by linear_combination e6⟩

/-- `X'` at weight ten is no product of three top forms of weight at most four. -/
theorem phi_ten' {u v w : Pl} (hu : u ∈ Mid a b) (hv : v ∈ Mid a b) (hw : w ∈ Mid a b) (du : u.natDegree ≤ 4)
    (dv : v.natDegree ≤ 4) (dw : w.natDegree ≤ 4) (d : u.natDegree + v.natDegree + w.natDegree = 10) (le : u.natDegree ≤ v.natDegree)
    (le' : v.natDegree ≤ w.natDegree) {c : K}
    (e : ι c * φ = u.leadingCoeff * v.leadingCoeff * w.leadingCoeff) : c = 0 := by
  rcases (by omega : u.natDegree = 2 ∧ v.natDegree = 4 ∧ w.natDegree = 4 ∨ u.natDegree = 3 ∧ v.natDegree = 3 ∧
    w.natDegree = 4) with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;> rw [lc_eq a₁, lc_eq a₂, lc_eq a₃] at e
  · obtain ⟨p, q, e₁, -⟩ := of_pole_le_two (hu.1 2)
    obtain ⟨u0, u2, m, e₂⟩ := hv.2.2
    obtain ⟨w0, w2, m1, e₃⟩ := hw.2.2
    exact phi_244 h2 h3 ha hb (by rw [e, e₁, e₂, e₃])
  · obtain ⟨β, μ, e₁⟩ := hu.2.1
    obtain ⟨β', μ', e₂⟩ := hv.2.1
    obtain ⟨w0, w2, m1, e₃⟩ := hw.2.2
    exact phi_334 h2 h3 ha hb (by rw [e, e₁, e₂, e₃])

theorem phi_ten {u v w : Pl} (hu : u ∈ Mid a b) (hv : v ∈ Mid a b) (hw : w ∈ Mid a b) (du : u.natDegree ≤ 4)
    (dv : v.natDegree ≤ 4) (dw : w.natDegree ≤ 4) (d : u.natDegree + v.natDegree + w.natDegree = 10) {c : K}
    (e : ι c * φ = u.leadingCoeff * v.leadingCoeff * w.leadingCoeff) : c = 0 := by
  rcases le_total u.natDegree v.natDegree with h₁ | h₁ <;> rcases le_total v.natDegree w.natDegree with h₂ | h₂ <;>
    rcases le_total u.natDegree w.natDegree with h₃ | h₃
  · exact phi_ten' h2 h3 ha hb hu hv hw du dv dw d h₁ h₂ e
  · exact phi_ten' h2 h3 ha hb hu hv hw du dv dw d h₁ h₂ e
  · exact phi_ten' h2 h3 ha hb hu hw hv du dw dv (by omega) h₃ h₂ (by rw [e]; ring)
  · exact phi_ten' h2 h3 ha hb hw hu hv dw du dv (by omega) h₃ h₁ (by rw [e]; ring)
  · exact phi_ten' h2 h3 ha hb hv hu hw dv du dw (by omega) h₁ h₃ (by rw [e]; ring)
  · exact phi_ten' h2 h3 ha hb hv hw hu dv dw du (by omega) h₂ h₃ (by rw [e]; ring)
  · exact phi_ten' h2 h3 ha hb hw hv hu dw dv du (by omega) h₂ h₁ (by rw [e]; ring)
  · exact phi_ten' h2 h3 ha hb hw hv hu dw dv du (by omega) h₂ h₁ (by rw [e]; ring)

/-- The parts of weight four after a first product of weight at most four. -/
theorem exists_sh {u₁ v₁ : Pl} (hu₁ : u₁ ∈ Low0 a b) (hv₁ : v₁ ∈ Low0 a b) (d₁ : (u₁ * v₁).natDegree ≤ 4) :
    ∃ E : Submodule K (Fn a b), (E = Submodule.span K {1, x ^ 2} ∨ E = Submodule.span K {l, n}) ∧
      u₁ * v₁ ∈ Sh E ∧ Low0 a b ≤ Sh E := by
  have mid := mid_of_mem h2 h3 (Submodule.mul_mem_mul (Low0.low hu₁) (Low0.low hv₁))
  have low : ∀ {E : Submodule K (Fn a b)}, l ∈ E → Low0 a b ≤ Sh E := fun {E} hl r hr => by
    refine ⟨mid_of_mem h2 h3 (Low.sq (Low0.low hr)), hr.1, ?_⟩
    obtain ⟨-, -, -, -, -, c4, c5, -, -, -, -, e⟩ := hr
    rw [e, mul_zero, add_zero, ← Algebra.smul_def]
    exact E.smul_mem _ hl
  have co : ∃ s1 s3 s4 : K, (u₁ * v₁).coeff 4 = ι s1 * l + ι s3 * n + ι s4 * x ^ 2 ∧ (s4 ≠ 0 → s3 = 0) := by
    obtain ⟨du, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := hu₁
    obtain ⟨dv, k0, k1, k2, k3, k4, k5, f0, f1, f2, f3, f4⟩ := hv₁
    refine ⟨c0 * k4 + c4 * k0, c1 * k3 + c3 * k1, c2 * k2, ?_, fun h => ?_⟩
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.sub_self, e0, e1, e2,
        e3, e4, f0, f1, f2, f3, f4, map_add, map_mul]
      ring
    · have x0 : x ≠ 0 := fun h0 => by simpa [h0, pole_zero] using pole_fnX (a := a) (b := b)
      have nz : ∀ {c : K}, c ≠ 0 → ι c * x ≠ 0 := fun hc h0 => hc (scalar_eq_zero x0 h0)
      have gu : 2 ≤ u₁.natDegree := le_natDegree_of_ne_zero (e2 ▸ nz (left_ne_zero_of_mul h))
      have gv : 2 ≤ v₁.natDegree := le_natDegree_of_ne_zero (f2 ▸ nz (right_ne_zero_of_mul h))
      rw [natDegree_mul (fun h0 => by simp [h0] at gu) fun h0 => by simp [h0] at gv] at d₁
      rw [coeff_eq_zero_of_natDegree_lt (by omega)] at e3 f3
      rw [scalar_eq_zero (fnN_ne_zero h2) e3.symm, scalar_eq_zero (fnN_ne_zero h2) f3.symm]; ring
  obtain ⟨s1, s3, s4, e, z⟩ := co
  by_cases h4 : s4 = 0
  · refine ⟨_, .inr rfl, ⟨mid, d₁, ?_⟩, low (Submodule.subset_span (by simp))⟩
    exact Submodule.mem_span_pair.2 ⟨s1, s3, by rw [e, h4]; simp [Algebra.smul_def]⟩
  · have hl : l ∈ Submodule.span K {1, x ^ 2} :=
      Submodule.mem_span_pair.2 ⟨a, 3, by simp only [fnL, Algebra.smul_def, map_ofNat]; ring⟩
    refine ⟨_, .inl rfl, ⟨mid, d₁, ?_⟩, low hl⟩
    exact Submodule.mem_span_pair.2 ⟨s1 * a, 3 * s1 + s4, by
      rw [e, z h4]; simp only [fnL, Algebra.smul_def, map_add, map_mul, map_ofNat, map_zero]; ring⟩

theorem phi_twelve {E : Submodule K (Fn a b)} (hE : E = Submodule.span K {1, x ^ 2} ∨ E = Submodule.span K {l, n})
    {t₁ t₂ t₃ σ : Fn a b} (h₁ : t₁ ∈ E) (h₂ : t₂ ∈ E) (h₃ : t₃ ∈ E) (hσ : pole σ ≤ 2) (σ0 : σ ≠ 0) {c : K}
    (e : ι c * (φ * σ ^ 2) = t₁ * t₂ * t₃) : c = 0 := by
  obtain ⟨p, q, rfl, -⟩ := of_pole_le_two hσ
  have k : c * p ^ 2 = 0 ∧ c * q ^ 2 = 0 := by
    rcases hE with rfl | rfl <;> obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.1 h₁ <;>
      obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.1 h₂ <;> obtain ⟨a₃, b₃, rfl⟩ := Submodule.mem_span_pair.1 h₃
    · exact phi_sq_even h2 h3 ha hb (s0 := a₁ * a₂ * a₃) (s2 := a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃)
        (s4 := a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃) (s6 := b₁ * b₂ * b₃) (by
          rw [e]; simp only [Algebra.smul_def, map_add, map_mul]; ring)
    · exact phi_sq_ln h2 h3 ha hb (A := a₁ * a₂ * a₃) (B := a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃)
        (C := a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃) (D := b₁ * b₂ * b₃) (by
          rw [e, ← fnN_sq']; simp only [Algebra.smul_def, map_add, map_mul]; ring)
  by_contra hc
  exact σ0 (by simp [pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 k.1).resolve_left hc),
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 k.2).resolve_left hc)])

end Forms

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
include h2 h3 ha hb hf

/-- A power of the top form of `Z'` times at most two small forms is no top form of another target. -/
theorem not_mu_mul {σ θ t₁ t₂ : Fn a b} {δ k r j₁ j₂ : ℕ} {c c' : K} (hδ : 5 ≤ δ) (hp : pole σ + 4 ≤ δ) (σ0 : σ ≠ 0)
    (hθ : ∀ c : K, n ∣ ι c * θ → c = 0) (hk : k = 2 → θ = φ) (hr : 1 ≤ r) (s₁ : Small j₁ t₁) (s₂ : Small j₂ t₂)
    (d : k * δ = r * δ + j₁ + j₂) (e : ι c * (θ * σ ^ k) = ι c' * (n * σ) ^ r * t₁ * t₂) : c = 0 := by
  obtain ⟨p₁, b₁, v₁⟩ := s₁
  obtain ⟨p₂, b₂, v₂⟩ := s₂
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have lo : r + 1 ≤ k := by
    by_contra h
    have := Nat.mul_le_mul_right δ (show k + 1 ≤ r + 1 by omega)
    rw [add_mul k] at this; omega
  have hi : k ≤ r + 2 := by
    by_contra h
    have := Nat.mul_le_mul_right δ (show r + 1 + 2 ≤ k by omega)
    rw [add_mul (r + 1)] at this; omega
  rcases (by omega : k = r + 1 ∨ k = r + 2) with rfl | rfl
  · exact hθ c ⟨ι c' * n ^ r * t₁ * t₂, mul_right_cancel₀ (pow_ne_zero (r + 1) σ0) (by linear_combination e)⟩
  have dδ : δ = j₁ + j₂ := by rw [show r + 2 = r + 1 + 1 by omega, add_mul (r + 1)] at d; omega
  have e' : ι c * θ * σ = ι c' * n ^ (r + 1) * t₁ * t₂ :=
    mul_right_cancel₀ (pow_ne_zero (r + 1) σ0) (by linear_combination e)
  by_contra hc
  obtain ⟨g, rfl⟩ := eq_smul_n h2 h3 ha hb hf (((prime_n h2 h3 ha hb hf).dvd_or_dvd
    (⟨ι c' * n ^ r * t₁ * t₂, by rw [e']; ring⟩ : n ∣ ι c * θ * σ)).resolve_left fun h => hc (hθ c h)) (by omega)
  have g0 : c * g ≠ 0 := mul_ne_zero hc fun h0 => σ0 (by simp [h0])
  have e'' : ι (c * g) * θ = ι c' * n ^ r * t₁ * t₂ :=
    mul_right_cancel₀ (fnN_ne_zero h2) (by rw [map_mul]; linear_combination e')
  rcases r with _ | r
  · rw [hk rfl, pow_zero, mul_one, mul_assoc] at e''
    have q₁ := (pole_targets h2 h3 (a := a) (b := b) g0 0).1
    have q₂ := pole_mul_le (ι c') (t₁ * t₂)
    have q₃ := pole_mul_le t₁ t₂
    rw [map_zero, zero_mul, add_zero, e''] at q₁
    rw [pole_algebraMap] at q₂
    exact g0 (phi_notMem' h2 h3 ha hb (e'' ▸ mul_mem (ι_mem _) (mul_mem (v₁ (by omega)) (v₂ (by omega)))))
  · exact g0 (hθ _ ⟨ι c' * n ^ r * t₁ * t₂, by rw [e'']; ring⟩)

variable {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree) 
  (hm : InCone (C (fnN a b) * s))
include hδ hp hm

theorem not_high_of_mu {F : Pl} {r j₁ j₂ : ℕ} {t₁ t₂ : Fn a b} {c' : K} (hr : 1 ≤ r) (s₁ : Small j₁ t₁) (s₂ : Small j₂ t₂)
    (d : F.natDegree = r * s.natDegree + j₁ + j₂) (e : F.leadingCoeff = ι c' * (n * s.leadingCoeff) ^ r * t₁ * t₂) :
    ¬HighS s F := by
  have σ0 : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  have hΔ := disc_ne h2 ha hf
  rintro (⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩)
  · exact hc (not_mu_mul h2 h3 ha hb hf hδ hp σ0 (fun c h => not_n_dvd_phi h2 hΔ (k := 0) (by simpa using h))
      (fun _ => rfl) hr s₁ s₂ (d'.symm.trans d) (e'.symm.trans e))
  · exact hc (not_mu_mul h2 h3 ha hb hf hδ hp σ0 (fun c h => not_n_dvd_nu h2 hΔ h) (by omega) hr s₁ s₂
      (d'.symm.trans d) (e'.symm.trans e))
  · exact hc (not_mu_mul h2 h3 ha hb hf hδ hp σ0 (fun c h => not_n_dvd_lam h2 h3 hΔ h) (by omega) hr s₁ s₂
      (d'.symm.trans d) (e'.symm.trans e))

theorem not_high_shallow {u₁ v₁ u₂ v₂ u v w : Pl} (hu₁ : u₁ ∈ Low0 a b) (hv₁ : v₁ ∈ Low0 a b)
    (d₁ : (u₁ * v₁).natDegree ≤ 4) (hu₂ : u₂ ∈ Gift s ⊔ Submodule.span K {u₁ * v₁})
    (hv₂ : v₂ ∈ Gift s ⊔ Submodule.span K {u₁ * v₁})
    (hu : u ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hv : v ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hw : w ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hn : u ∉ Gift s ⊔ Submodule.span K {u₁ * v₁}) (huv : Proper u v) : ¬HighS s (u * v + w) := by
  have ms := fun (V : Submodule K Pl) (w y : Pl) => @mem_step K _ Pl _ _ V w y
  have σ0 : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  have one : (1 : Pl) ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} := Submodule.mem_sup_left (one_mem_Gift s)
  rcases huv with h0 | huv
  · rw [h0, zero_add]
    exact not_high_two_steps h2 h3 ha hb hf hδ hp hm (Submodule.mul_mem_mul (Submodule.mem_sup_left hu₁)
      (Submodule.mem_sup_left hv₁)) (step_le_mul one (Submodule.mul_mem_mul hu₂ hv₂) hw)
  obtain ⟨E, hE, hpE, low⟩ := exists_sh h2 h3 ha hb hu₁ hv₁ d₁
  have dm : (C n * s).natDegree = s.natDegree := natDegree_C_mul (fnN_ne_zero h2)
  have lm : (C n * s).leadingCoeff = n * s.leadingCoeff := by rw [leadingCoeff_mul, leadingCoeff_C]
  -- the values after the first product
  have k₁ : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, InCone y ∧ y.natDegree ≤ s.natDegree ∧
      (∃ c : K, y.coeff s.natDegree = ι c * (n * s.leadingCoeff)) ∧ (y ∈ Sh E ∨ y.natDegree = s.natDegree) :=
    fun y hy => by
      obtain ⟨β, y', hy', rfl⟩ := (ms _ _ _).1 hy
      obtain ⟨α, r, hr, rfl⟩ := (ms _ _ _).1 hy'
      have m : β • (u₁ * v₁) + r ∈ Sh E := add_mem ((Sh E).smul_mem β hpE) (low hr)
      rw [show β • (u₁ * v₁) + (α • (C n * s) + r) = α • (C n * s) + (β • (u₁ * v₁) + r) by abel]
      generalize β • (u₁ * v₁) + r = r' at m
      have := m.2.1
      have := natDegree_smul_le α (C n * s)
      have := natDegree_add_le (α • (C n * s)) r'
      refine ⟨(InCone.smul' hm α).add m.1.1, by omega, ⟨α, ?_⟩, ?_⟩
      · rw [coeff_add, coeff_smul', coeff_eq_zero_of_natDegree_lt (by omega : r'.natDegree < s.natDegree), add_zero,
          coeff_C_mul, coeff_natDegree]
      · by_cases hα : α = 0
        · rw [hα, zero_smul, zero_add]; exact .inl m
        · have d := (top_smul hα (C n * s)).1
          exact .inr (by rw [(top_add (by omega)).1, d, dm])
  generalize Gift s ⊔ Submodule.span K {u₁ * v₁} = W at *
  clear hpE low d₁ hu₁ hv₁
  have pos : ∀ {y y' : Pl}, y ∈ W → y' ∈ W → u ∈ W ⊔ Submodule.span K {y * y'} → 1 ≤ y.natDegree := fun hy hy' h => by
    by_contra g0
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2
      (mul_mem_of_const (k₁ _ hy).1 (by omega) hy'))] at h
    exact hn h
  have g₁ := pos hu₂ hv₂ hu
  have g₂ := pos hv₂ hu₂ (mul_comm u₂ v₂ ▸ hu)
  have dq : (u₂ * v₂).natDegree = u₂.natDegree + v₂.natDegree :=
    natDegree_mul (fun h0 => by simp [h0] at g₁) fun h0 => by simp [h0] at g₂
  -- the values after the second product, if it is the largest
  have k₂ : s.natDegree < (u₂ * v₂).natDegree → ∀ y ∈ W ⊔ Submodule.span K {u₂ * v₂}, y ∈ W ∨
      y.natDegree = (u₂ * v₂).natDegree ∧ ∃ β : K, y.leadingCoeff = ι β * (u₂.leadingCoeff * v₂.leadingCoeff) :=
    fun lt y hy => by
      obtain ⟨β, y', hy', rfl⟩ := (ms _ _ _).1 hy
      by_cases hβ : β = 0
      · rw [hβ, zero_smul, zero_add]; exact .inl hy'
      · obtain ⟨e, e'⟩ := top_smul hβ (u₂ * v₂)
        have := (k₁ y' hy').2.1
        obtain ⟨d, d'⟩ := top_add (u := β • (u₂ * v₂)) (v := y') (by omega)
        exact .inr ⟨d.trans e, β, by rw [d', e', leadingCoeff_mul]⟩
  have top : s.natDegree < (u₂ * v₂).natDegree → (u * v + w).natDegree = u.natDegree + v.natDegree ∧
      (u * v + w).leadingCoeff = u.leadingCoeff * v.leadingCoeff := fun lt => by
    have du := ((k₂ lt u hu).resolve_left hn).1
    have dw : w.natDegree ≤ (u₂ * v₂).natDegree := by
      rcases k₂ lt w hw with h | h
      · have := (k₁ w h).2.1; omega
      · omega
    obtain ⟨d, e⟩ := top_add (u := u * v) (v := w) (by omega)
    exact ⟨d.trans huv.2.2, e.trans (leadingCoeff_mul ..)⟩
  have form : ∀ y ∈ W, ∃ (r j : ℕ) (t : Fn a b) (c : K), Small j t ∧ y.natDegree = r * s.natDegree + j ∧
      y.leadingCoeff = ι c * (n * s.leadingCoeff) ^ r * t := fun y hy => by
    obtain ⟨-, -, ⟨c, e⟩, m | d⟩ := k₁ y hy
    · exact ⟨0, _, _, 1, Sh.small m, by simp, by simp⟩
    · exact ⟨1, 0, 1, c, small_one, by simpa using d, by rw [lc_eq d, e]; simp⟩
  by_cases both : u₂ ∈ Sh E ∧ v₂ ∈ Sh E
  swap
  · wlog h₂ : u₂ ∉ Sh E generalizing u₂ v₂
    · rw [mul_comm u₂ v₂] at hu hv hw dq k₂ top
      rw [mul_comm u₂.leadingCoeff] at k₂
      exact this hv₂ hu₂ hu hv hw g₂ g₁ (by omega) k₂ top (fun h => both h.symm) fun h => both ⟨not_not.1 h₂, h⟩
    obtain ⟨-, -, ⟨c, e⟩, k⟩ := k₁ u₂ hu₂
    have d := k.resolve_left h₂
    rw [← lc_eq d] at e
    obtain ⟨r, j, t, c', st, dt, et⟩ := form v₂ hv₂
    obtain ⟨dF, eF⟩ := top (by omega)
    obtain ⟨du, β, eu⟩ := (k₂ (by omega) u hu).resolve_left hn
    rcases k₂ (by omega) v hv with m | ⟨dv, β', ev⟩
    · obtain ⟨r', j', t', c'', st', dt', et'⟩ := form v m
      exact not_high_of_mu h2 h3 ha hb hf hδ hp hm (r := 1 + r + r') (c' := β * c * c' * c'') (by omega) st st'
        (by rw [dF, du, dq, d, dt, dt']; ring) (by rw [eF, eu, e, et, et']; simp only [map_mul]; ring)
    · exact not_high_of_mu h2 h3 ha hb hf hδ hp hm (r := 1 + r + (1 + r)) (c' := β * c * c' * (β' * c * c')) (by omega)
        st st (by rw [dF, du, dv, dq, d, dt]; ring) (by rw [eF, eu, ev, e, et]; simp only [map_mul]; ring)
  obtain ⟨m₁, m₂⟩ := both
  have b₁ := m₁.2.1
  have b₂ := m₂.2.1
  rcases Nat.lt_or_ge s.natDegree (u₂ * v₂).natDegree with lt | le
  swap
  · refine not_high_of_le h2 h3 ha hb hf hδ hp hm (U := W ⊔ Submodule.span K {u₂ * v₂})
      (h := (u₂ * v₂).coeff s.natDegree) (fun y hy => ?_) (fun σ' c k σ0' e => ?_)
      (add_mem (Submodule.mul_mem_mul hu hv) (by simpa using Submodule.mul_mem_mul hw (Submodule.mem_sup_left one)))
    · obtain ⟨β, y', hy', rfl⟩ := (ms _ _ _).1 hy
      obtain ⟨-, d, ⟨α, e⟩, -⟩ := k₁ y' hy'
      exact ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans le) d), α, β, by
        rw [coeff_add, coeff_smul', e, add_comm]⟩
    · have q₁ := (pole_targets h2 h3 (a := a) (b := b) one_ne_zero (-k)).1
      rw [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at q₁
      have g0 : φ - ι k * f ≠ 0 := fun h0 => by rw [h0, pole_zero] at q₁; omega
      have q₂ := pole_mul σ0' g0
      have q₃ := pole_mul_le (ι c) ((u₂ * v₂).coeff s.natDegree)
      have q₄ := (m₁.1.1.mul m₂.1.1) s.natDegree
      rw [← e, q₁] at q₂
      rw [pole_algebraMap] at q₃
      have := le_natDegree_of_ne_zero (right_ne_zero_of_mul (e ▸ mul_ne_zero σ0' g0))
      obtain ⟨p, q, rfl, z⟩ := of_pole_le_two (t := σ') (by omega)
      rw [z (by omega), map_zero, zero_mul, add_zero] at e σ0'
      rw [show s.natDegree = 8 by omega, coeff_eight b₁ b₂] at e
      have p0 : p = 0 := phi_notMem h2 h3 ha hb (a := a) (b := b) (k := -(p * k)) (by
        rw [show ι p * φ + ι (-(p * k)) * f = ι p * (φ - ι k * f) by rw [map_neg, map_mul]; ring, ← e]
        exact mul_mem (ι_mem _) (mul_mem (Mid.ev m₁.1) (Mid.ev m₂.1)))
      exact σ0' (by rw [p0, map_zero])
  obtain ⟨dF, eF⟩ := top lt
  obtain ⟨du, β, eu⟩ := (k₂ lt u hu).resolve_left hn
  have kv : v ∈ Sh E ∨ v.natDegree = s.natDegree ∨ v.natDegree = (u₂ * v₂).natDegree :=
    (k₂ lt v hv).elim (fun m => (k₁ v m).2.2.2.imp_right .inl) fun h => .inr (.inr h.1)
  intro hi
  have m₃ : v ∈ Sh E := kv.resolve_right fun h => by rcases hi with h' | h' | h' <;> omega
  have b₃ := m₃.2.1
  obtain ⟨d', c, hc, e'⟩ := hi.resolve_right fun h => by rcases h with h' | h' <;> omega
  rw [eF, eu] at e'
  have mβ := (Sh E).smul_mem β m₁
  have β0 : β ≠ 0 := fun h0 => mul_ne_zero ((map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc)
    (mul_ne_zero dX_ne_zero (pow_ne_zero 2 σ0)) (by rw [← e', h0]; simp)
  obtain ⟨dβ, eβ⟩ := top_smul β0 u₂
  rcases (by omega : s.natDegree = 5 ∨ s.natDegree = 6) with d5 | d6
  · obtain ⟨p, q, eσ, z⟩ := of_pole_le_two (t := s.leadingCoeff) (by omega)
    rw [z (by omega), map_zero, zero_mul, add_zero] at eσ
    have := phi_ten h2 h3 ha hb mβ.1 m₂.1 m₃.1 mβ.2.1 b₂ b₃ (by omega) (c := c * p ^ 2) (by
      rw [eβ, map_mul, map_pow, ← eσ]; linear_combination -e')
    exact σ0 (by rw [eσ, pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hc), map_zero])
  · refine hc (phi_twelve h2 h3 ha hb hE mβ.2.2 m₂.2.2 m₃.2.2 (by omega) σ0 ?_)
    rw [← lc_eq (by omega : (β • u₂).natDegree = 4), ← lc_eq (by omega : v₂.natDegree = 4),
      ← lc_eq (by omega : v.natDegree = 4), eβ, ← e']
    ring

end NistP.LowerBound.OnCurve
