import NistP.Formulas.LowerBound.ScaledDescent
import NistP.Formulas.LowerBound.CurveSeven
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Seven products are the least on a curve without a point of order two, over any denominator

The model is that of `NistP.Formulas.LowerBound.CurveSeven`. If the curve has no point of order two over the field, the bound
holds at every scale, so on P-384 and P-521 for all programs that are right at the points over the prime field, given with any
`Z ≠ 0`, and for a fixed `a ≠ 0` with `b` free.

**The proof.** At a scale of positive weight the target `Z'` can be given away for one product. Then three products reach no
combination of the other targets: their top parts have zeros that no product of few known top parts has.

**Not covered.** `a = 0` or `b = 0`, curves with a point of order two at scales that are not constants, `Z = 1`, other or longer
states, several doublings together, division, branches.
-/
namespace NistP.LowerBound

open Polynomial

variable {K : Type*} [Field K] {a b : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
  (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0) {k : ℕ} {W : Submodule K (Fn a b)[X]}
include h2 h3 ha hb hf

local notation "sX" => curveX a b
local notation "sN" => curveN a b
local notation "sL" => curveL a b

theorem seven_le_of_common_factor {s : (Fn a b)[X]} (hs : s ≠ 0) (h : Reach (curveInputs a b) k W)
    (hX : C (ofX a b (dX a b)) * s ^ 2 ∈ W) (hN : C (ofX a b (dN a b)) * s ^ 3 ∈ W)
    (hL : C (ofX a b (dL a b)) * s ^ 4 ∈ W) (hZ : C (fnN a b) * s ∈ W) : 7 ≤ k := by
  have cone := h.reachSum.inCone h2 h3 _ hX
  have key : ∀ i, s.coeff i ≠ 0 → (s ^ 2).coeff (2 * i) = s.coeff i ^ 2 → pole (s.coeff i) + 4 ≤ i := fun i hi e => by
    have := cone (2 * i)
    rw [coeff_C_mul, e, pole_mul dX_ne_zero (pow_ne_zero 2 hi), pole_pow, pole_ofX, natDegree_dX] at this
    omega
  have top := key s.natDegree (leadingCoeff_ne_zero.2 hs) (coeff_pow_of_natDegree_le le_rfl)
  have bot := key s.natTrailingDegree (trailingCoeff_nonzero_iff_nonzero.2 hs) (by
    rw [pow_two, two_mul, coeff_mul_natTrailingDegree_add_natTrailingDegree, pow_two]; rfl)
  rcases le_or_gt 5 s.natDegree with hδ | hδ
  · exact OnCurve.seven_le_scaled h2 h3 ha hb hf hδ top h hX hN hL hZ
  have d4 : s.natDegree = 4 := by omega
  rw [d4] at top
  obtain ⟨c, r, e, hr⟩ := of_pole_le_two (t := s.coeff 4) (by omega)
  rw [hr (by omega), map_zero, zero_mul, add_zero] at e
  obtain rfl : s = c • X ^ 4 := by
    ext1 i
    rw [coeff_smul, coeff_X_pow]
    split_ifs with hi
    · rw [hi, e, Algebra.algebraMap_eq_smul_one]
    · rw [smul_zero]
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc : c ≠ 0 := by rintro rfl; simp at hs
  simp only [smul_pow, mul_smul_comm, ← pow_mul, Submodule.smul_mem_iff _ (pow_ne_zero _ hc),
    Submodule.smul_mem_iff _ hc] at hX hN hL hZ
  exact OnCurve.seven_le_const h2 h3 ha hb (OnCurve.disc_ne h2 ha hf) h hX hN hL hZ

/-- STATUS: On one curve `y² = x³ + a x + b` with `a b ≠ 0` whose cubic has no root in the field, of characteristic not 2 or 3,
a division-free program that computes `u² X', u³ N', u⁴ L', u N Z` from `X, N, L, Z` of a general point with `Z` free, for any
scale `u ≠ 0` (a polynomial in `Z` over the polynomials in `x, y`), has at least seven multiplications. -/
theorem seven_le_on_curve {u : (Fn a b)[X]} (hu : u ≠ 0) (h : Reach (curveInputs a b) k W)
    (hX : u ^ 2 * dblX sX sN sL ∈ W) (hN : u ^ 3 * dblN sX sN sL ∈ W) (hL : u ^ 4 * dblL sX sN sL ∈ W)
    (hZ : u * sN * X ∈ W) : 7 ≤ k := by
  obtain ⟨eX, eN, eL⟩ := curve_targets (a := a) (b := b)
  refine seven_le_of_common_factor h2 h3 ha hb hf (s := u * X ^ 4) (mul_ne_zero hu (pow_ne_zero _ X_ne_zero)) h ?_ ?_ ?_ ?_
  · convert hX using 1; rw [eX]; ring
  · convert hN using 1; rw [eN]; ring
  · convert hL using 1; rw [eL]; ring
  · convert hZ using 1; rw [curveN]; ring

/-- STATUS: On such a curve any four values `X'', N'', L'', Z''` with `Z'' ≠ 0` that stand for the same point and tangent as
`X', N', L', -N Z` need seven multiplications. -/
theorem seven_le_on_curve_of_same_point (h : Reach (curveInputs a b) k W) {pX pN pL pZ : (Fn a b)[X]} (mX : pX ∈ W)
    (mN : pN ∈ W) (mL : pL ∈ W) (mZ : pZ ∈ W) (hZ : pZ ≠ 0) (hX : pX * (-(sN * X)) ^ 2 = dblX sX sN sL * pZ ^ 2)
    (hN : pN * (-(sN * X)) ^ 3 = dblN sX sN sL * pZ ^ 3) (hL : pL * (-(sN * X)) ^ 4 = dblL sX sN sL * pZ ^ 4) :
    7 ≤ k := by
  obtain ⟨s, hs, rfl, rfl, rfl, rfl⟩ := exists_factor h2 (OnCurve.disc_ne h2 ha hf) hZ hX hN hL
  exact seven_le_of_common_factor h2 h3 ha hb hf hs h mX mN mL (W.neg_mem_iff.1 mZ)

/-- STATUS: On such a curve with points at more than 1300 different x-coordinates, four polynomials in `X, N, L, Z` whose values
are `(X, N, L, Z)` of the double, over any denominator, at the points of this curve given with any `Z ≠ 0`, need at least
seven products (constants of the field are free); they may fail by returning `Z' = 0`, but not always. -/
theorem seven_le_of_doublesOn [DecidableEq K] (S : Finset K) (hS : 1300 < S.card)
    (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀) {pX pN pL pZ : B K} (hk : k ∈ Enough [pX, pN, pL, pZ])
    (h : DoublesOn a b pX pN pL pZ) : 7 ≤ k := by
  by_contra hlt
  refine hlt ?_
  obtain ⟨W, hW, hm⟩ := hk
  obtain ⟨V, hV, hm'⟩ := hW.map (onCurve a b).toRingHom id (fun c y => by simp) onCurve_inputs
  have mem : ∀ p ∈ [pX, pN, pL, pZ], onCurve a b p ∈ V := fun p hp => hm' _ (hm p hp)
  have deg : ∀ p ∈ [pX, pN, pL, pZ], (onCurve a b p).natDegree ≤ 256 := fun p hp =>
    (hV.reachSum.natDegree_le _ (mem p hp)).trans (by
      have := Nat.pow_le_pow_right two_pos (show k ≤ 6 by omega); omega)
  obtain ⟨hZ, eX, eN, eL⟩ := same_point_of_doublesOn h2 h3 h (deg pX (by simp)) (deg pN (by simp)) (deg pL (by simp))
    (deg pZ (by simp)) S (by omega) hP
  exact seven_le_on_curve_of_same_point h2 h3 ha hb hf hV (mem pX (by simp)) (mem pN (by simp)) (mem pL (by simp))
    (mem pZ (by simp)) hZ eX eN eL

omit ha hb hf in
/-- STATUS: Over any field of characteristic not 2 or 3 and for any fixed `a ≠ 0`, with `X, N, Z` free and
`L = 3 X² + a Z⁴`, a division-free program that computes `u² X', u³ N', u⁴ L', u N Z` from `X, N, L, Z`, for any polynomial
`u ≠ 0` in `X, N, Z`, has at least seven multiplications. -/
theorem seven_le_of_fixed_a_scale (a : Kˣ) {u : XNZ K} (hu : u ≠ 0) {W : Submodule K (XNZ K)}
    (h : Reach (fixedInputs a) k W) (hX : u ^ 2 * dblX (.X 0) (.X 1) (tangentL a) ∈ W)
    (hN : u ^ 3 * dblN (.X 0) (.X 1) (tangentL a) ∈ W) (hL : u ^ 4 * dblL (.X 0) (.X 1) (tangentL a) ∈ W)
    (hZ : u * .X 1 * .X 2 ∈ W) : 7 ≤ k := by
  -- a point over the algebraic closure where the scale is not 0, and the curve through `(x₀, t)` for a variable `t`
  let σ₀ := algebraMap K (AlgebraicClosure K)
  let τ := algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
  let σ : K →+* RatFunc (AlgebraicClosure K) := (τ.comp C).comp σ₀
  have hτ : Function.Injective τ := IsFractionRing.injective _ _
  have hσ : Function.Injective σ := σ.injective
  have h2' : (2 : RatFunc (AlgebraicClosure K)) ≠ 0 := fun h => h2 (hσ (by simpa [map_ofNat] using h))
  have h3' : (3 : RatFunc (AlgebraicClosure K)) ≠ 0 := fun h => h3 (hσ (by simpa [map_ofNat] using h))
  have h2₀ : (2 : AlgebraicClosure K) ≠ 0 := fun h => h2 (σ₀.injective (by simpa [map_ofNat] using h))
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → AlgebraicClosure K, MvPolynomial.eval v (MvPolynomial.map σ₀ u * .X 2) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := MvPolynomial.funext (q := 0) fun v => (hall v).trans (map_zero _).symm
    simp only [mul_eq_zero, MvPolynomial.X_ne_zero, or_false] at h0
    exact hu (MvPolynomial.map_injective σ₀ σ₀.injective (by simpa using h0))
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  obtain ⟨hu', hZ'⟩ := hv
  obtain ⟨x₀, hx⟩ : ∃ x₀, v 0 = x₀ * v 2 ^ 2 := ⟨v 0 / v 2 ^ 2, by field_simp⟩
  obtain ⟨y₀, hy⟩ : ∃ y₀, v 1 = 2 * y₀ * v 2 ^ 3 := ⟨v 1 / (2 * v 2 ^ 3), by field_simp⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x₀ ^ 3 + σ₀ a * x₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = τ (X ^ 2 - C c) := ⟨_, rfl⟩
  have hf : ∀ e, e ^ 3 + σ a * e + b ≠ 0 := fun e he => by
    obtain ⟨r, rfl⟩ := isInteger_of_is_root_of_monic (A := (AlgebraicClosure K)[X]) (K := RatFunc (AlgebraicClosure K))
      (p := X ^ 3 + C (C (σ₀ a)) * X + C (X ^ 2 - C c)) (by monicity!) (r := e) (by
        simpa [hb, σ, τ] using he)
    have e₀ : r ^ 3 + (C (σ₀ a) * r + (X ^ 2 - C c)) = 0 := hτ (by simpa [hb, σ, τ, add_assoc] using he)
    rcases Nat.eq_zero_or_pos r.natDegree with d | d
    · rw [eq_C_of_natDegree_eq_zero d] at e₀
      have := congrArg (·.coeff 2) e₀
      simp only [← C_pow, ← C_mul, coeff_add, coeff_sub, coeff_C, coeff_X_pow, coeff_zero] at this
      norm_num at this
    · have d₁ := natDegree_add_le (C (σ₀ a) * r) (X ^ 2 - C c)
      have d₂ := natDegree_C_mul_le (σ₀ a) r
      have := natDegree_add_eq_left_of_natDegree_lt (p := r ^ 3) (q := C (σ₀ a) * r + (X ^ 2 - C c)) (by
        rw [natDegree_X_pow_sub_C] at d₁; rw [natDegree_pow]; omega)
      rw [e₀, natDegree_zero, natDegree_pow] at this
      omega
  have t0 : 2 * τ X ≠ 0 := mul_ne_zero h2' fun h => X_ne_zero (hτ (by simpa using h))
  have hP : IsAff (.some (τ (C x₀)) (τ X) (nonsingular_of_two_mul_ne_zero (by simp [hb, hc, σ]) t0) : Pt (σ a) b)
    (τ (C x₀)) (τ X) := ⟨_, rfl⟩
  let ψ : XNZ K →+* (Fn (σ a) b)[X] :=
    ((onCurve (σ a) b).toRingHom.comp (MvPolynomial.rename ![0, 1, 3]).toRingHom).comp (MvPolynomial.map σ)
  have ψx : ψ (.X 0) = curveX (σ a) b := by simp [ψ, onCurve]
  have ψn : ψ (.X 1) = curveN (σ a) b := by simp [ψ, onCurve]
  have ψz : ψ (.X 2) = X := by simp [ψ, onCurve]
  have ψc : ∀ c : K, ψ (.C c) = algebraMap _ _ (σ c) := fun c => by simp [ψ]
  have ψl : ψ (tangentL a) = curveL (σ a) b := by
    simp only [tangentL, map_add, map_mul, map_pow, map_ofNat, ψx, ψz, ψc, curveX, curveL, fnL,
      Polynomial.algebraMap_apply]
    ring
  obtain ⟨V, hV, hm⟩ := h.map ψ σ (W₀ := curveInputs (σ a) b)
    (fun c y => by rw [MvPolynomial.smul_eq_C_mul, map_mul, ψc, Algebra.smul_def]) fun g hg => by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> refine Submodule.subset_span ?_ <;> simp [ψx, ψn, ψl, ψz]
      | zero => simp
      | add g g' _ _ hg hg' => simpa using add_mem hg hg'
      | smul c g _ hg =>
        rw [MvPolynomial.smul_eq_C_mul, map_mul, ψc, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hg
  refine seven_le_on_curve h2' h3' (fun h => a.ne_zero (hσ (by simpa using h))) (fun h0 => hf 0 (by simpa using h0)) hf
    (u := ψ u) (fun h0 => hu' ?_) hV (by simpa only [dblX, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hX)
    (by simpa only [dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hN)
    (by simpa only [dblL, dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hL)
    (by simpa only [map_mul, ψn, ψz] using hm _ hZ)
  have e := eval_onCurve hP (τ (C (v 2))) (MvPolynomial.rename ![0, 1, 3] (MvPolynomial.map σ u))
  rw [show onCurve (σ a) b (MvPolynomial.rename ![0, 1, 3] (MvPolynomial.map σ u)) = ψ u from rfl, h0,
    Polynomial.map_zero, eval_zero, MvPolynomial.eval_rename] at e
  have key : ∀ p : XNZ K, ∃ w : (AlgebraicClosure K)[X], w.eval y₀ = MvPolynomial.eval v (MvPolynomial.map σ₀ p) ∧
      τ w = MvPolynomial.eval (![τ (C x₀) * τ (C (v 2)) ^ 2, 2 * τ X * τ (C (v 2)) ^ 3,
        (3 * τ (C x₀) ^ 2 + σ a) * τ (C (v 2)) ^ 4, τ (C (v 2))] ∘ ![0, 1, 3]) (MvPolynomial.map σ p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C k => exact ⟨C (σ₀ k), by simp, by simp [σ]⟩
    | add p q hp hq =>
      obtain ⟨w, e₁, e₂⟩ := hp
      obtain ⟨w', e₁', e₂'⟩ := hq
      exact ⟨w + w', by simp only [eval_add, map_add, e₁, e₁'], by simp only [map_add, e₂, e₂']⟩
    | mul_X p i hp =>
      obtain ⟨w, e₁, e₂⟩ := hp
      refine ⟨w * ![C x₀ * C (v 2) ^ 2, 2 * X * C (v 2) ^ 3, C (v 2)] i, ?_, ?_⟩
      · simp only [eval_mul, map_mul, e₁, MvPolynomial.map_X, MvPolynomial.eval_X]
        fin_cases i <;> simp [hx, hy]
      · simp only [map_mul, e₂, MvPolynomial.map_X, MvPolynomial.eval_X]
        fin_cases i <;> simp [map_ofNat]
  obtain ⟨w, e₁, e₂⟩ := key u
  rw [← e₁, hτ (e₂.trans (e.symm.trans (map_zero τ).symm)), eval_zero]

end NistP.LowerBound

namespace NistP.Curve
open NistP.LowerBound
variable (C : Curve)

theorem three_cast_ne_zero : (3 : C.F) ≠ 0 := fun h => by
  have := Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 C.p).1 h)
  have := C.p_lower
  have := Nat.pow_le_pow_right two_pos (show 2 ≤ C.bits - 1 by have := C.bits_large; omega)
  omega

theorem cubic_no_root (e : C.F) : e ^ 3 + -3 * e + C.b ≠ 0 := fun h => by
  obtain ⟨P, hP⟩ := exists_isAff_of_disc C.two_ne_zero C.disc_ne (x := e) (y := 0) (by rw [h]; simp)
  have := (C.zsmul_eq_zero_iff hP.ne_zero 2).1 (by rw [two_zsmul]; exact hP.add_self_eq_zero_iff.2 (by simp))
  have := Int.le_of_dvd two_pos this
  have := C.n_lower
  have := Nat.pow_le_pow_right two_pos (show 1 ≤ C.bits - 1 by have := C.bits_large; omega)
  omega

/-- STATUS: On P-384 and P-521 (any `Curve`), seven is exactly the least number of multiplications for four polynomials in
`X, N, L, Z` over the prime field whose values are `(X, N, L, Z)` of the double, over any denominator, at the points of the
curve given with any `Z ≠ 0`; they may fail by returning `Z' = 0`, but not always. -/
theorem isLeast_seven_products : IsLeast {k | ∃ pX pN pL pZ : B C.F, k ∈ Enough [pX, pN, pL, pZ] ∧
    DoublesOn (-3 : C.F) C.b pX pN pL pZ} 7 := by
  constructor
  · obtain ⟨W, hW, hm⟩ := (LowerBound.isLeast_seven C.two_ne_zero C.three_cast_ne_zero).1
    refine ⟨_, _, _, _, ⟨W, hW, ?_⟩, doublesOn_targets C.two_ne_zero C.G_isAff fun h => ?_⟩
    · simpa using hm
    · have := Int.le_of_dvd two_pos ((C.zsmul_eq_zero_iff C.G_ne_zero 2).1
        (by rw [two_zsmul]; exact C.G_isAff.add_self_eq_zero_iff.2 (by simp [h])))
      have := C.n_lower
      have := Nat.pow_le_pow_right two_pos (show 2 ≤ C.bits - 1 by have := C.bits_large; omega)
      omega
  · rintro k ⟨_, _, _, _, hk, h⟩
    obtain ⟨S, hS, hP⟩ := C.exists_abscissas (m := 1300) (by norm_num)
    exact seven_le_of_doublesOn C.two_ne_zero C.three_cast_ne_zero (neg_ne_zero.2 C.three_cast_ne_zero) (fun h0 => C.cubic_no_root 0 (by simp [h0]))
      C.cubic_no_root S hS hP hk h

end NistP.Curve
