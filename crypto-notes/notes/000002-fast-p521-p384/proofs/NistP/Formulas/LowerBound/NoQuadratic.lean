import NistP.Formulas.LowerBound.CurveFn
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# No field lies between the functions of `P` and those of `2 P`

If `x³ + a x + b` has no root in the field of constants, a function of `P` that solves a quadratic equation over the
functions of `2 P` is itself a function of `2 P`. The x-coordinate `x` solves a quartic equation over these functions, and a
quadratic factor of the quartic would give a root of the cubic.
-/
namespace NistP.LowerBound

open Polynomial IntermediateField

/-- The equation of `x(P)` when `x(2 P) = w`. -/
noncomputable def halving {L : Type*} [Field L] (a b w : L) : L[X] :=
  X ^ 4 - C (4 * w) * X ^ 3 - C (2 * a) * X ^ 2 - C (8 * b + 4 * a * w) * X + C (a ^ 2 - 4 * b * w)

section Quartic
variable {L : Type*} [Field L] {a b w : L}

theorem monic_halving : (halving a b w).Monic := by unfold halving; monicity!

theorem natDegree_halving : (halving a b w).natDegree = 4 := by unfold halving; compute_degree!

theorem eq_of_monic_two {m : L[X]} (hm : m.Monic) (hd : m.natDegree = 2) :
    m = X ^ 2 + C (m.coeff 1) * X + C (m.coeff 0) := by
  have e : m.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  conv_lhs => rw [m.as_sum_range_C_mul_X_pow, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e, map_one]
  ring

theorem root_of_factor (h2 : (2 : L) ≠ 0) {m : L[X]} (hm : m.Monic) (hd : m.natDegree = 2)
    (h : m ∣ halving a b w) : ∃ e : L, e ^ 3 + a * e + b = 0 := by
  obtain ⟨m', e⟩ := h
  have hm' : m'.Monic := hm.of_mul_monic_left (e ▸ monic_halving)
  have hd' : m'.natDegree = 2 := by
    have := natDegree_halving (a := a) (b := b) (w := w)
    rw [e, hm.natDegree_mul hm'] at this
    omega
  rw [eq_of_monic_two hm hd, eq_of_monic_two hm' hd'] at e
  generalize m.coeff 1 = p, m.coeff 0 = q, m'.coeff 1 = r, m'.coeff 0 = s at e
  have E : C (p + r + 4 * w) * X ^ 3 + C (q + s + p * r + 2 * a) * X ^ 2 + C (p * s + r * q + 8 * b + 4 * a * w) * X ^ 1
      + C (q * s - (a ^ 2 - 4 * b * w)) * X ^ 0 = (0 : L[X]) := by
    simp only [halving, map_add, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
    linear_combination -e
  have c := fun i => congrArg (fun f => f.coeff i) E
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at c
  have E1 : p + r + 4 * w = 0 := by simpa using c 3
  have E2 : q + s + p * r + 2 * a = 0 := by simpa using c 2
  have E3 : p * s + r * q + 8 * b + 4 * a * w = 0 := by simpa using c 1
  have E4 : q * s - (a ^ 2 - 4 * b * w) = 0 := by simpa using c 0
  have h8 : (8 : L) ≠ 0 := by
    rw [show (8 : L) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  by_cases hp : p = r
  · subst hp
    have hw : p = -2 * w := mul_left_cancel₀ h2 (by linear_combination E1)
    subst hw
    exact ⟨w, mul_left_cancel₀ h8 (by linear_combination E3 + 2 * w * E2)⟩
  have hd0 : p - r ≠ 0 := sub_ne_zero.2 hp
  refine ⟨-(q - s) / (p - r), ?_⟩
  have key : -(q - s) ^ 3 - a * (q - s) * (p - r) ^ 2 + b * (p - r) ^ 3 = 0 := mul_left_cancel₀ h8 (by
    linear_combination
      (p^3 - 3*p^2*r + 4*p^2*w + 3*p*r^2 - 16*q*w - r^3 - 4*r^2*w + 16*s*w) * E3
      + (-4*a*p^2 + 16*a*q + 4*a*r^2 - 16*a*s + 2*p^3*r - 2*p^3*w - 2*p^2*q + 6*p^2*r*w + 6*p^2*s - 8*p^2*w^2
        - 2*p*r^3 - 6*p*r^2*w - 8*q^2 - 6*q*r^2 + 32*q*w^2 + 2*r^3*w + 2*r^2*s + 8*r^2*w^2 + 8*s^2 - 32*s*w^2) * E2
      + (-2*p^3*r^2 + 2*p^3*r*w - p^3*s - p^2*q*r + 2*p^2*q*w + 2*p^2*r^3 - 4*p^2*r*s + 2*p^2*s*w + 2*p*q^2
        + 4*p*q*r^2 - 8*p*q*r*w + 4*p*q*s - 2*p*r^3*w + p*r^2*s + 8*p*r*s*w - 6*p*s^2 + 6*q^2*r - 8*q^2*w + q*r^3
        - 2*q*r^2*w - 4*q*r*s - 2*r^2*s*w - 2*r*s^2 + 8*s^2*w) * E1
      + (-8*p^2 + 32*q + 8*r^2 - 32*s) * E4)
  field_simp
  linear_combination key

/-- A cubic without a root has none among the quotients of polynomials. -/
theorem no_root_quotient (hroot : ∀ e : L, e ^ 3 + a * e + b ≠ 0) {P R : L[X]} (hR : R ≠ 0) :
    P ^ 3 + C a * (P * R ^ 2) + C b * R ^ 3 ≠ 0 := fun h => by
  set m := max P.natDegree R.natDegree with hm
  have hP : P.natDegree ≤ m := le_max_left _ _
  have hR' : R.natDegree ≤ m := le_max_right _ _
  have c := congrArg (fun f => f.coeff (3 * m)) h
  have c₂ : (P * R ^ 2).coeff (3 * m) = P.coeff m * R.coeff m ^ 2 := by
    rw [show 3 * m = m + 2 * m by ring, coeff_mul_add_eq_of_natDegree_le hP
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hR')), coeff_pow_of_natDegree_le hR']
  simp only [coeff_add, coeff_C_mul, coeff_pow_of_natDegree_le hP, coeff_pow_of_natDegree_le hR', c₂,
    coeff_zero] at c
  by_cases hβ : R.coeff m = 0
  · have hα : P.coeff m = 0 := by
      rw [hβ] at c
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination c)
    rcases max_choice P.natDegree R.natDegree with e | e
    · have P0 : P = 0 := leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← e]; exact hα)
      have : m = R.natDegree := by rw [hm, P0]; simp
      exact hR (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← this]; exact hβ))
    · exact hR (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← e]; exact hβ))
  · refine hroot (P.coeff m / R.coeff m) ?_
    field_simp
    linear_combination c

end Quartic

variable {k : Type*} [Field k] {a b : k}

theorem aeval_ratX_ne_zero {p : k[X]} (hp : p ≠ 0) : aeval (ratX a b) p ≠ 0 := fun h =>
  transcendental_ratX ⟨p, hp, h⟩

theorem two_ne_zero_ratFn (h2 : (2 : k) ≠ 0) : (2 : RatFn a b) ≠ 0 := by
  have := (map_ne_zero (algebraMap k (RatFn a b))).2 h2
  rwa [map_ofNat] at this

theorem exists_rep' (z : RatFn a b) : ∃ p q r : k[X], r ≠ 0 ∧
    z * aeval (ratX a b) r = aeval (ratX a b) p + aeval (ratX a b) q * ratY a b := by
  obtain ⟨p, q, r, hr, e⟩ := exists_rep z
  exact ⟨p, q, r, hr, by rw [← toRat_ofX, ← toRat_ofX, ← toRat_ofX, e, map_add, map_mul, ratY]⟩

/-- The cubic has no root among the functions on the curve either. -/
theorem no_root_ratFn (h2 : (2 : k) ≠ 0) (hroot : ∀ e : k, e ^ 3 + a * e + b ≠ 0) (e : RatFn a b) :
    e ^ 3 + algebraMap k _ a * e + algebraMap k _ b ≠ 0 := fun he => by
  have quot : ∀ (t : RatFn a b) (P R : k[X]), R ≠ 0 → t * aeval (ratX a b) R = aeval (ratX a b) P →
      t ^ 3 + algebraMap k _ a * t + algebraMap k _ b ≠ 0 := fun t P R hR e ht => by
    refine aeval_ratX_ne_zero (a := a) (b := b) (no_root_quotient hroot (P := P) hR) ?_
    simp only [map_add, map_mul, map_pow, aeval_C, ← e]
    linear_combination aeval (ratX a b) R ^ 3 * ht
  obtain ⟨φ, φp, φy⟩ := exists_lift (a := a) (b := b) (algebraMap k (RatFn a b)) (ratX a b) (-ratY a b)
    (by rw [neg_sq, ratY_sq, algebraMap_ratFn, algebraMap_ratFn]) (fun p hp => aeval_ratX_ne_zero hp)
  have φp' : ∀ p : k[X], φ (aeval (ratX a b) p) = aeval (ratX a b) p := fun p => by
    conv_lhs => rw [← toRat_ofX, φp]
    rfl
  have φc : ∀ c : k, φ (algebraMap k _ c) = algebraMap k _ c := fun c => by simpa using φp' (C c)
  obtain ⟨p, q, r, hr, h⟩ := exists_rep' e
  have h' := congrArg φ h
  have he' := congrArg φ he
  simp only [map_add, map_mul, map_pow, map_zero, φp', φc, φy] at h' he'
  by_cases hc : φ e = e
  · refine quot e p r hr (mul_left_cancel₀ (two_ne_zero_ratFn h2) ?_) he
    rw [hc] at h'
    linear_combination h + h'
  · have hs : e ^ 2 + e * φ e + φ e ^ 2 + algebraMap k _ a = 0 :=
      mul_left_cancel₀ (sub_ne_zero.2 hc) (by linear_combination he' - he)
    refine quot (-(e + φ e)) (-(2 * p)) r hr ?_ ?_
    · simp only [map_neg, map_mul, map_ofNat]
      linear_combination -h - h'
    · linear_combination he - (2 * e + φ e) * hs

variable [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b}

theorem IsDoubling.x_mul (h2 : (2 : k) ≠ 0) (hσ : IsDoubling σ) :
    σ (ratX a b) * (2 * ratY a b) ^ 2 = (3 * ratX a b ^ 2 + cst a b a) ^ 2 - 2 * (2 * ratY a b) ^ 2 * ratX a b := by
  have hy : 2 * ratY a b ≠ 0 := mul_ne_zero (two_ne_zero_ratFn h2) ratY_ne_zero
  have hl : lam a b * (2 * ratY a b) = 3 * ratX a b ^ 2 + cst a b a := by rw [lam, div_mul_cancel₀ _ hy]
  rw [(hσ.formulas h2).1, ← hl]
  ring

theorem IsDoubling.y_mul (h2 : (2 : k) ≠ 0) (hσ : IsDoubling σ) :
    σ (ratY a b) * (2 * ratY a b) = (3 * ratX a b ^ 2 + cst a b a) * (ratX a b - σ (ratX a b)) - 2 * ratY a b ^ 2 := by
  have hy : 2 * ratY a b ≠ 0 := mul_ne_zero (two_ne_zero_ratFn h2) ratY_ne_zero
  have hl : lam a b * (2 * ratY a b) = 3 * ratX a b ^ 2 + cst a b a := by rw [lam, div_mul_cancel₀ _ hy]
  rw [(hσ.formulas h2).2, ← (hσ.formulas h2).1]
  linear_combination (ratX a b - σ (ratX a b)) * hl

section Between
variable (L : Type*) [Field L] [Algebra k L] [Algebra L (RatFn a b)] [IsScalarTower k L (RatFn a b)]

theorem aeval_halving (h2 : (2 : k) ≠ 0) (hσ : IsDoubling σ) {w : L} (hw : algebraMap L _ w = σ (ratX a b)) :
    aeval (ratX a b) (halving (algebraMap k L a) (algebraMap k L b) w) = 0 := by
  simp only [halving, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C, aeval_X, hw,
    ← IsScalarTower.algebraMap_apply, algebraMap_ratFn]
  linear_combination -hσ.x_mul h2 + (4 * σ (ratX a b) + 8 * ratX a b) * ratY_sq (a := a) (b := b)

theorem natDegree_minpoly_ne_two (h2 : (2 : k) ≠ 0) (hroot : ∀ e : k, e ^ 3 + a * e + b ≠ 0) (hσ : IsDoubling σ)
    {w : L} (hw : algebraMap L _ w = σ (ratX a b)) : (minpoly L (ratX a b)).natDegree ≠ 2 := fun hd => by
  have h0 := aeval_halving L h2 hσ hw
  have h2' : (2 : L) ≠ 0 := by
    have := (map_ne_zero (algebraMap k L)).2 h2
    rwa [map_ofNat] at this
  obtain ⟨e, he⟩ := root_of_factor h2' (minpoly.monic ⟨_, monic_halving, h0⟩) hd (minpoly.dvd L _ h0)
  refine no_root_ratFn h2 hroot (algebraMap L (RatFn a b) e) ?_
  simpa only [map_add, map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply] using
    congrArg (algebraMap L (RatFn a b)) he

end Between

/-- The functions of `2 P` and `x` give all functions. -/
theorem adjoin_ratX_eq_top (h2 : (2 : k) ≠ 0) (hσ : IsDoubling σ) : σ.fieldRange⟮ratX a b⟯ = ⊤ := by
  set S := σ.fieldRange⟮ratX a b⟯
  have old : ∀ z, σ z ∈ S := fun z => S.algebraMap_mem (⟨σ z, z, rfl⟩ : σ.fieldRange)
  have hx : ratX a b ∈ S := mem_adjoin_simple_self _ _
  have hc : ∀ c : k, algebraMap k (RatFn a b) c ∈ S := fun c => σ.commutes c ▸ old _
  have hp : ∀ p : k[X], aeval (ratX a b) p ∈ S := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c => rw [aeval_monomial]; exact mul_mem (hc c) (pow_mem hx n)
  have hy : ratY a b ∈ S := by
    have y0 : σ (ratY a b) ≠ 0 := (map_ne_zero σ).2 ratY_ne_zero
    have e : ratY a b = ((3 * ratX a b ^ 2 + cst a b a) * (ratX a b - σ (ratX a b))
        - 2 * (ratX a b ^ 3 + cst a b a * ratX a b + cst a b b)) / (2 * σ (ratY a b)) := by
      rw [eq_div_iff (mul_ne_zero (two_ne_zero_ratFn h2) y0), ← ratY_sq]
      linear_combination hσ.y_mul h2
    have hc' : ∀ c : k, cst a b c ∈ S := fun c => algebraMap_ratFn (a := a) (b := b) c ▸ hc c
    rw [e]
    exact div_mem (sub_mem (mul_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx 2)) (hc' a)) (sub_mem hx (old _)))
      (mul_mem (ofNat_mem _ 2) (add_mem (add_mem (pow_mem hx 3) (mul_mem (hc' a) hx)) (hc' b))))
      (mul_mem (ofNat_mem _ 2) (old _))
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨p, q, r, hr, e⟩ := exists_rep' z
  rw [eq_div_of_mul_eq (aeval_ratX_ne_zero hr) e]
  exact div_mem (add_mem (hp p) (mul_mem (hp q) hy)) (hp r)

/-- If the cubic has no root in `k`, a function that solves a quadratic equation over the functions of `2 P` is a function
of `2 P`. -/
theorem exists_eq_of_quadratic (h2 : (2 : k) ≠ 0) (hroot : ∀ e : k, e ^ 3 + a * e + b ≠ 0) (hσ : IsDoubling σ)
    {z A B C : RatFn a b} (hne : ¬(A = 0 ∧ B = 0 ∧ C = 0)) (h : σ A * z ^ 2 + σ B * z + σ C = 0) :
    ∃ z', σ z' = z := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun hB => hne ⟨hA, hB, by simpa [hA, hB] using h⟩
    refine ⟨-C / B, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff ((map_ne_zero σ).2 hB)]
    rw [hA, map_zero] at h
    linear_combination -h
  by_contra hz
  set M := σ.fieldRange
  let τ : RatFn a b → M := fun z => ⟨σ z, z, rfl⟩
  have hτ : ∀ z, algebraMap M (RatFn a b) (τ z) = σ z := fun _ => rfl
  have hg := aeval_halving M h2 hσ (hτ (ratX a b))
  have hxi : IsIntegral M (ratX a b) := ⟨_, monic_halving, hg⟩
  have hfin : Module.finrank M (RatFn a b) = (minpoly M (ratX a b)).natDegree := by
    rw [← adjoin.finrank hxi, adjoin_ratX_eq_top h2 hσ, finrank_top']
  have : FiniteDimensional M (RatFn a b) := Module.finite_of_finrank_pos (hfin ▸ minpoly.natDegree_pos hxi)
  have h4 : (minpoly M (ratX a b)).natDegree ≤ 4 :=
    (natDegree_le_of_dvd (minpoly.dvd M _ hg) monic_halving.ne_zero).trans natDegree_halving.le
  have hzi : IsIntegral M z := Algebra.IsIntegral.isIntegral z
  have hz2 : (minpoly M z).natDegree = 2 := by
    have hq : aeval z (X ^ 2 + Polynomial.C (τ (B / A)) * X + Polynomial.C (τ (C / A)) : M[X]) = 0 := by
      have A0 : σ A ≠ 0 := (map_ne_zero σ).2 hA
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hτ, map_div₀]
      field_simp
      linear_combination h
    have hm : (X ^ 2 + Polynomial.C (τ (B / A)) * X + Polynomial.C (τ (C / A)) : M[X]).Monic := by monicity!
    have hle : (minpoly M z).natDegree ≤ 2 :=
      (natDegree_le_of_dvd (minpoly.dvd M _ hq) hm.ne_zero).trans (by compute_degree)
    have h1 : (minpoly M z).natDegree ≠ 1 := fun h1 => by
      obtain ⟨⟨_, z', rfl⟩, e⟩ := minpoly.natDegree_eq_one_iff.1 h1
      exact hz ⟨z', e⟩
    have := minpoly.natDegree_pos hzi
    omega
  have tower := Module.finrank_mul_finrank M M⟮z⟯ (RatFn a b)
  rw [adjoin.finrank hzi, hz2, hfin] at tower
  have n₀ := natDegree_minpoly_ne_two M h2 hroot hσ (hτ (ratX a b))
  have : IsScalarTower k M⟮z⟯ (RatFn a b) := .of_algebraMap_eq fun _ => rfl
  have n₁ := natDegree_minpoly_ne_two M⟮z⟯ h2 hroot hσ (w := algebraMap M M⟮z⟯ (τ (ratX a b))) rfl
  have le₁ : (minpoly M⟮z⟯ (ratX a b)).natDegree ≤ Module.finrank M⟮z⟯ (RatFn a b) := minpoly.natDegree_le _
  have pos₁ := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := M⟮z⟯) (ratX a b))
  have h1 : (minpoly M⟮z⟯ (ratX a b)).natDegree = 1 := by omega
  obtain ⟨t, ht⟩ := minpoly.natDegree_eq_one_iff.1 h1
  have top : M⟮z⟯ = ⊤ := by
    rw [eq_top_iff, ← adjoin_ratX_eq_top h2 hσ, adjoin_simple_le_iff, ← ht]
    exact t.2
  have := adjoin.finrank hzi
  rw [top, finrank_top', hz2, hfin] at this
  exact n₀ this

end NistP.LowerBound
