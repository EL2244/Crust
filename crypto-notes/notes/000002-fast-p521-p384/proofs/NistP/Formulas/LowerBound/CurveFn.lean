import NistP.Formulas.LowerBound.PeriodicDefs
import NistP.Formulas.LowerBound.Orders

/-!
# Functions on a curve: coordinates, conjugation, maps out of the field of functions
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b : K}

/-- The cubic `x³ + a x + b`. -/
noncomputable def cub (a b : K) : K[X] := X ^ 3 + C a * X + C b

theorem natDegree_cub : (cub a b).natDegree = 3 := by unfold cub; compute_degree!

theorem cub_ne_zero : cub a b ≠ 0 := fun h => by simpa [h] using (natDegree_cub (a := a) (b := b))

theorem fnY_sq' : fnY a b ^ 2 = ofX a b (cub a b) := fnY_sq

theorem ofX_injective : Function.Injective (ofX a b) := FaithfulSMul.algebraMap_injective K[X] (Fn a b)

theorem toRat_injective : Function.Injective (toRat a b) := IsFractionRing.injective (Fn a b) (RatFn a b)

theorem exists_parts_fn (f : Fn a b) : ∃ p q : K[X], f = ofX a b p + ofX a b q * fnY a b := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  refine ⟨p, q, ?_⟩
  simp only [CoordinateRing.smul, mul_one, ofX, fnY]
  rfl

/-- `p² - q² (x³ + a x + b)` vanishes only for `p = q = 0`: the degrees have different parities. -/
theorem eq_zero_of_norm {p q : K[X]} (h : p ^ 2 - q ^ 2 * cub a b = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simpa using h
  exfalso
  have hp : p ≠ 0 := fun hp => by
    subst hp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_eq_zero, mul_eq_zero,
      pow_eq_zero_iff] at h
    exact h.elim hq cub_ne_zero
  have e := congrArg natDegree (sub_eq_zero.1 h)
  rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq) cub_ne_zero, natDegree_pow, natDegree_cub] at e
  omega

theorem conj_mul (p q : K[X]) : (ofX a b p + ofX a b q * fnY a b) * (ofX a b p - ofX a b q * fnY a b)
    = ofX a b (p ^ 2 - q ^ 2 * cub a b) := by
  rw [map_sub, map_mul, map_pow, map_pow, ← fnY_sq']; ring

theorem eq_zero_of_parts {p q : K[X]} (h : ofX a b p + ofX a b q * fnY a b = 0) : p = 0 ∧ q = 0 := by
  apply eq_zero_of_norm (a := a) (b := b)
  apply ofX_injective (a := a) (b := b)
  rw [← conj_mul, h, zero_mul, map_zero]

/-- A constant as a rational function. -/
noncomputable def cst (a b : K) (c : K) : RatFn a b := toRat a b (ofX a b (C c))

theorem algebraMap_ratFn (c : K) : algebraMap K (RatFn a b) c = cst a b c := by
  rw [cst, IsScalarTower.algebraMap_apply K (Fn a b) (RatFn a b)]
  congr 1

theorem toRat_ofX (p : K[X]) : toRat a b (ofX a b p) = aeval (ratX a b) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, algebraMap_ratFn, cst, ratX, fnX]

theorem transcendental_ratX : Transcendental K (ratX a b) := by
  rw [Transcendental, isAlgebraic_iff_not_injective, not_not, injective_iff_map_eq_zero]
  intro p hp
  rw [← toRat_ofX] at hp
  exact ofX_injective (map_eq_zero_iff _ toRat_injective |>.1 hp |>.trans (map_zero _).symm)

theorem ratY_ne_zero : ratY a b ≠ 0 := fun h => by
  have : ofX a b 0 + ofX a b 1 * fnY a b = 0 := by
    apply toRat_injective
    simpa [ratY] using h
  exact one_ne_zero (eq_zero_of_parts this).2

theorem ratY_sq : ratY a b ^ 2 = ratX a b ^ 3 + cst a b a * ratX a b + cst a b b := by
  rw [ratY, ← map_pow, fnY_sq', cub, ratX, fnX, cst, cst]
  simp only [map_add, map_mul, map_pow]

/-- Every function is `p(x) + q(x) y` over a polynomial denominator. -/
theorem exists_rep (z : RatFn a b) : ∃ p q r : K[X], r ≠ 0 ∧
    z * toRat a b (ofX a b r) = toRat a b (ofX a b p + ofX a b q * fnY a b) := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Fn a b) z
  have g0 := nonZeroDivisors.ne_zero hg
  obtain ⟨p, q, rfl⟩ := exists_parts_fn f
  obtain ⟨p', q', rfl⟩ := exists_parts_fn g
  obtain ⟨P, Q, hPQ⟩ := exists_parts_fn ((ofX a b p + ofX a b q * fnY a b) * (ofX a b p' - ofX a b q' * fnY a b))
  refine ⟨P, Q, p' ^ 2 - q' ^ 2 * cub a b, fun h => g0 ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_norm h; simp
  have gr : toRat a b (ofX a b p' + ofX a b q' * fnY a b) ≠ 0 := (map_ne_zero_iff _ toRat_injective).2 g0
  have key : ∀ u v w : RatFn a b, v ≠ 0 → u / v * (v * w) = u * w := fun u v w hv => by field_simp
  rw [← hPQ, ← conj_mul, map_mul, map_mul]
  exact key _ _ _ gr

section Lift
variable {L : Type*} [Field L]

/-- A map out of the field of functions: `x ↦ ξ`, `y ↦ η`, for a point `(ξ, η)` whose x-coordinate is no root of a polynomial. -/
theorem exists_lift (ρ : K →+* L) (ξ η : L) (he : η ^ 2 = ξ ^ 3 + ρ a * ξ + ρ b)
    (hinj : ∀ p : K[X], p ≠ 0 → p.eval₂ ρ ξ ≠ 0) :
    ∃ φ : RatFn a b →+* L, (∀ p, φ (toRat a b (ofX a b p)) = p.eval₂ ρ ξ) ∧ φ (ratY a b) = η := by
  let i : K[X] →+* L := eval₂RingHom ρ ξ
  have hpol : (short a b).polynomial.eval₂ i η = 0 := by
    simp only [short, WeierstrassCurve.Affine.polynomial, i, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X, coe_eval₂RingHom, map_zero, zero_mul, add_zero, mul_zero, zero_add]
    linear_combination he
  let φ₀ : Fn a b →+* L := AdjoinRoot.lift i η hpol
  have φp : ∀ p, φ₀ (ofX a b p) = p.eval₂ ρ ξ := fun p => AdjoinRoot.lift_of hpol
  have φy : φ₀ (fnY a b) = η := by
    simp only [φ₀, fnY, CoordinateRing.mk]
    exact (AdjoinRoot.lift_mk hpol _).trans (by simp)
  have inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨p, q, rfl⟩ := exists_parts_fn f
    rw [map_add, map_mul, φp, φp, φy] at hf
    have : (p ^ 2 - q ^ 2 * cub a b).eval₂ ρ ξ = 0 := by
      have e : (p ^ 2 - q ^ 2 * cub a b).eval₂ ρ ξ = (p.eval₂ ρ ξ + q.eval₂ ρ ξ * η) * (p.eval₂ ρ ξ - q.eval₂ ρ ξ * η) := by
        simp only [eval₂_sub, eval₂_mul, eval₂_pow, cub, eval₂_add, eval₂_X, eval₂_C]
        linear_combination (q.eval₂ ρ ξ) ^ 2 * he
      rw [e, hf, zero_mul]
    obtain ⟨rfl, rfl⟩ := eq_zero_of_norm (not_not.1 fun h => hinj _ h this)
    simp
  refine ⟨IsFractionRing.lift inj, fun p => ?_, ?_⟩
  · rw [IsFractionRing.lift_algebraMap, φp]
  · rw [ratY, IsFractionRing.lift_algebraMap, φy]

theorem ringHom_ext' {φ ψ : RatFn a b →+* L} (hc : ∀ c, φ (cst a b c) = ψ (cst a b c))
    (hx : φ (ratX a b) = ψ (ratX a b)) (hy : φ (ratY a b) = ψ (ratY a b)) : φ = ψ := by
  have hp : ∀ p : K[X], φ (toRat a b (ofX a b p)) = ψ (toRat a b (ofX a b p)) := fun p => by
    induction p using Polynomial.induction_on with
    | C c => exact hc c
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c ih =>
      have e : toRat a b (ofX a b (C c * X ^ (n + 1))) = toRat a b (ofX a b (C c * X ^ n)) * ratX a b := by
        rw [ratX, fnX, ← map_mul, ← map_mul, pow_succ, mul_assoc]
      rw [e, map_mul φ, map_mul ψ, ih, hx]
  refine IsFractionRing.ringHom_ext (A := Fn a b) fun f => ?_
  obtain ⟨p, q, rfl⟩ := exists_parts_fn f
  rw [map_add, map_mul, map_add, map_mul, map_add, map_mul, hp, hp]
  change _ + _ * φ (ratY a b) = _ + _ * ψ (ratY a b)
  rw [hy]

end Lift

section Dbl
variable [DecidableEq (RatFn a b)]

/-- The slope of the tangent at the generic point. -/
noncomputable def lam (a b : K) : RatFn a b := (3 * ratX a b ^ 2 + cst a b a) / (2 * ratY a b)

theorem IsDoubling.formulas (h2 : (2 : K) ≠ 0) {σ : RatFn a b →ₐ[K] RatFn a b} (hσ : IsDoubling σ) :
    σ (ratX a b) = lam a b ^ 2 - 2 * ratX a b ∧
      σ (ratY a b) = lam a b * (ratX a b - (lam a b ^ 2 - 2 * ratX a b)) - ratY a b := by
  obtain ⟨G, hG, h2G⟩ := hσ
  have h2' : (2 : RatFn a b) ≠ 0 := by
    have := (map_ne_zero (algebraMap K (RatFn a b))).2 h2
    rwa [map_ofNat] at this
  have hy : 2 * ratY a b ≠ 0 := mul_ne_zero h2' ratY_ne_zero
  have hl : lam a b * (2 * ratY a b) = 3 * ratX a b ^ 2 + toRat a b (ofX a b (C a)) := by
    rw [lam, div_mul_cancel₀ _ hy, cst]
  have hd := hG.double hy hl
  rw [two_nsmul] at h2G
  obtain ⟨e₁, e₂⟩ := h2G.unique hd
  exact ⟨e₁, e₂⟩

end Dbl

end NistP.LowerBound
