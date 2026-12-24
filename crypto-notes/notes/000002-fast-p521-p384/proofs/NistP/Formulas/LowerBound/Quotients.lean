import NistP.Formulas.LowerBound.Multiplier
import NistP.Formulas.LowerBound.FixedCurve
import NistP.Spec.P384
import NistP.Spec.P521
import Mathlib.LinearAlgebra.Lagrange

/-!
# Two levels a doubling: after divisions, and at the points of P-384 and P-521

The model is that of `NistP.Formulas.LowerBound.Levels`. The inputs may now be quotients of functions on the curve, such as
slopes or a table of multiples of `P` made affine before the run: finitely many such inputs save a number of levels that
does not depend on the length of the run. Programs from `x, y` that are only right at the points of P-384 or P-521 over the
prime field are covered for runs of up to 190 and 258 doublings; beyond half a scalar interpolation beats the bound. A
polynomial map that carries a state of quotients on, with `x(2ᵏ P)` one fixed quotient of polynomials in the `k`-th state, has
degree at least four.

**Not covered.** Divisions within the run, points that are no multiples of `P`, branches; for points, longer runs and inputs other
than `x, y`.
-/
namespace NistP.LowerBound

variable {K : Type*} [Field K] {a b : K}

theorem exists_numerator {V₀ : Submodule K (RatFn a b)} {h : Fn a b} {d : ℕ} (hd : pole h ≤ d)
    (h₀ : ∀ g ∈ V₀, ∃ g', pole g' ≤ d ∧ toRat a b g' = toRat a b h * g) (t : ℕ) :
    ∀ g ∈ Depth V₀ t, ∃ g', pole g' ≤ d * 2 ^ t ∧ toRat a b g' = toRat a b h ^ 2 ^ t * g := by
  induction t with
  | zero => simpa [Depth] using h₀
  | succ t ih =>
    have add : ∀ g₁ g₂ : RatFn a b,
        (∃ g', pole g' ≤ d * 2 ^ (t + 1) ∧ toRat a b g' = toRat a b h ^ 2 ^ (t + 1) * g₁) →
        (∃ g', pole g' ≤ d * 2 ^ (t + 1) ∧ toRat a b g' = toRat a b h ^ 2 ^ (t + 1) * g₂) →
        ∃ g', pole g' ≤ d * 2 ^ (t + 1) ∧ toRat a b g' = toRat a b h ^ 2 ^ (t + 1) * (g₁ + g₂) := by
      rintro g₁ g₂ ⟨p, hp, e⟩ ⟨q, hq, e'⟩
      exact ⟨p + q, (pole_add_le _ _).trans (max_le hp hq), by rw [map_add, e, e', mul_add]⟩
    intro g hg
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hg
    refine add _ _ ?_ (Submodule.mul_induction_on hw (fun g₁ h₁ g₂ h₂ => ?_) add)
    · obtain ⟨p, hp, e⟩ := ih v hv
      refine ⟨h ^ 2 ^ t * p, (pole_mul_le _ _).trans ?_, by rw [map_mul, map_pow, e, pow_succ 2, pow_mul]; ring⟩
      have := Nat.mul_le_mul_left (2 ^ t) hd
      rw [pole_pow, pow_succ, ← mul_assoc, mul_comm d]
      rw [mul_comm d] at hp
      omega
    · obtain ⟨p, hp, e⟩ := ih g₁ h₁
      obtain ⟨q, hq, e'⟩ := ih g₂ h₂
      exact ⟨p * q, (pole_mul_le _ _).trans (by rw [pow_succ, ← mul_assoc]; omega), by
        rw [map_mul, e, e', pow_succ 2, pow_mul]; ring⟩

theorem exists_common_denominator {V₀ : Submodule K (RatFn a b)} (hV : V₀.FG) : ∃ h : Fn a b, h ≠ 0 ∧ ∃ d, pole h ≤ d ∧
    ∀ g ∈ V₀, ∃ g', pole g' ≤ d ∧ toRat a b g' = toRat a b h * g := by
  induction V₀, hV using Submodule.fg_induction with
  | singleton y =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Fn a b) y
    have hq' := nonZeroDivisors.ne_zero hq
    refine ⟨q, hq', pole p + pole q, by omega, fun g hg => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
    refine ⟨c • p, (pole_smul_le _ _).trans (by omega), ?_⟩
    have := (map_ne_zero_iff _ (IsFractionRing.injective (Fn a b) (RatFn a b))).2 hq'
    rw [mul_smul_comm, toRat, mul_div_cancel₀ _ this, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  | sup V V' _ _ ih ih' =>
    obtain ⟨h, h0, d, hd, H⟩ := ih
    obtain ⟨h', h0', d', hd', H'⟩ := ih'
    refine ⟨h * h', mul_ne_zero h0 h0', d + d', (pole_mul_le _ _).trans (by omega), fun g hg => ?_⟩
    obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hg
    obtain ⟨p, hp, e⟩ := H v hv
    obtain ⟨p', hp', e'⟩ := H' v' hv'
    exact ⟨p * h' + h * p', (pole_add_le _ _).trans (max_le ((pole_mul_le _ _).trans (by omega))
      ((pole_mul_le _ _).trans (by omega))), by simp only [map_add, map_mul, e, e']; ring⟩

/-- The quotient `u / v` of two quotients of functions is `x(m P)` for the generic point. -/
def IsXMulRat [DecidableEq (RatFn a b)] (m : ℕ) (u v : RatFn a b) : Prop :=
  v ≠ 0 ∧ ∃ (G : GenericPt a b) (ξ η : RatFn a b), IsAff G (toRat a b (fnX a b)) (toRat a b (fnY a b)) ∧
    IsAff (m • G) ξ η ∧ u = ξ * v

section
variable [DecidableEq (RatFn a b)] (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
include h2 hD

/-- STATUS: On an elliptic curve in characteristic not 2, let the inputs be quotients with a common denominator `h ≠ 0`, and
let `h` and the numerators have poles of order at most `d` at infinity. If `x(m P) = u / v`, `m ≥ 1`, with `u` and `v` of
multiplicative depth `t`, then `2 m² ≤ d · 2ᵗ`. -/
theorem two_mul_sq_le_of_quotients {V₀ : Submodule K (RatFn a b)} {h : Fn a b} (h0 : h ≠ 0) {d : ℕ} (hd : pole h ≤ d)
    (h₀ : ∀ g ∈ V₀, ∃ g', pole g' ≤ d ∧ toRat a b g' = toRat a b h * g) {m t : ℕ} (hm : 1 ≤ m) {u v : RatFn a b}
    (hu : u ∈ Depth V₀ t) (hv : v ∈ Depth V₀ t) (huv : IsXMulRat m u v) : 2 * m ^ 2 ≤ d * 2 ^ t := by
  obtain ⟨u', du, eu⟩ := exists_numerator hd h₀ t u hu
  obtain ⟨v', -, ev⟩ := exists_numerator hd h₀ t v hv
  obtain ⟨hv0, G, ξ, η, hG, hmG, rfl⟩ := huv
  refine (IsXMulBy.pole h2 hD hm (v := v') ⟨fun e => ?_, G, ξ, η, hG, hmG, by rw [eu, ev]; ring⟩).trans du
  rw [e, map_zero] at ev
  exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (Fn a b) (RatFn a b))).2 h0)) hv0
    ev.symm

/-- STATUS: For finitely many inputs that are any quotients of functions on the curve, such as a table of multiples made
affine, there is a `d` with `2 m² ≤ d · 2ᵗ` for all `m ≥ 1` and all `u, v` of depth `t` with `x(m P) = u / v`. -/
theorem exists_two_mul_sq_le_of_fg {V₀ : Submodule K (RatFn a b)} (hV : V₀.FG) : ∃ d, ∀ m t, 1 ≤ m →
    ∀ u ∈ Depth V₀ t, ∀ v ∈ Depth V₀ t, IsXMulRat m u v → 2 * m ^ 2 ≤ d * 2 ^ t := by
  obtain ⟨h, h0, d, hd, h₀⟩ := exists_common_denominator hV
  exact ⟨d, fun m t hm u hu v hv huv => two_mul_sq_le_of_quotients h2 hD h0 hd h₀ hm hu hv huv⟩

end

/-! ## A repeated polynomial map that doubles has degree at least four -/

/-- The quotients with the denominator `h ^ e` whose numerator has a pole of order at most `d e`. -/
def Frac (h : Fn a b) (d e : ℕ) : Submodule K (RatFn a b) where
  carrier := {g | ∃ g', pole g' ≤ d * e ∧ toRat a b g' = toRat a b h ^ e * g}
  zero_mem' := ⟨0, by simp [pole_zero], by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨p, hp, e⟩ ⟨q, hq, e'⟩
    exact ⟨p + q, (pole_add_le _ _).trans (max_le hp hq), by rw [map_add, e, e', mul_add]⟩
  smul_mem' := by
    rintro c g ⟨p, hp, e⟩
    exact ⟨c • p, (pole_smul_le _ _).trans hp, by
      rw [mul_smul_comm, ← e, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]⟩

theorem Frac.mul {h : Fn a b} {d e e' : ℕ} {g g' : RatFn a b} (H : g ∈ Frac h d e) (H' : g' ∈ Frac h d e') :
    g * g' ∈ Frac h d (e + e') := by
  obtain ⟨p, hp, E⟩ := H
  obtain ⟨q, hq, E'⟩ := H'
  exact ⟨p * q, (pole_mul_le _ _).trans (by rw [mul_add]; omega), by rw [map_mul, E, E']; ring⟩

theorem Frac.one {h : Fn a b} {d : ℕ} (hd : pole h ≤ d) (e : ℕ) : (1 : RatFn a b) ∈ Frac h d e :=
  ⟨h ^ e, by rw [pole_pow, mul_comm]; exact Nat.mul_le_mul_right _ hd, by simp⟩

theorem Frac.aeval {σ : Type*} {h : Fn a b} {d e D : ℕ} (hd : pole h ≤ d) {s : σ → RatFn a b}
    (hs : ∀ i, s i ∈ Frac h d e) {p : MvPolynomial σ K} (hp : p.totalDegree ≤ D) :
    MvPolynomial.aeval s p ∈ Frac h d (D * e) := by
  have pow : ∀ i j, s i ^ j ∈ Frac h d (j * e) := fun i j => by
    induction j with
    | zero => simpa using Frac.one hd 0
    | succ j ih => simpa [pow_succ, add_mul] using Frac.mul ih (hs i)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have prod : ∀ t : Finset σ, ∏ i ∈ t, s i ^ m i ∈ Frac h d ((∑ i ∈ t, m i) * e) := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using Frac.one hd 0
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, add_mul]; exact Frac.mul (pow i _) ih
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((MvPolynomial.le_totalDegree hm).trans hp)
  simpa [hr, add_mul, Finsupp.prod, Finsupp.sum] using Frac.mul (prod m.support) (Frac.one hd (r * e))

/-- STATUS: On an elliptic curve in characteristic not 2, let a state of finitely many quotients of functions be carried on
by polynomials `F` of degree at most `D`, and let fixed polynomials `A, B` in the state after `k` steps give `x(2ᵏ P) = A / B`, for
every `k`. Then `D ≥ 4`. -/
theorem four_le_degree_of_iterate [DecidableEq (RatFn a b)] (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {σ : Type*} [Finite σ] (s : σ → RatFn a b) (F : σ → MvPolynomial σ K) {D : ℕ} (hF : ∀ i, (F i).totalDegree ≤ D)
    (A B : MvPolynomial σ K) (h : ∀ k, IsXMulRat (2 ^ k)
      (MvPolynomial.aeval ((fun t i => MvPolynomial.aeval t (F i))^[k] s) A)
      (MvPolynomial.aeval ((fun t i => MvPolynomial.aeval t (F i))^[k] s) B)) : 4 ≤ D := by
  by_contra hlt
  obtain ⟨q, h0, d, hd, h₀⟩ := exists_common_denominator (Submodule.fg_span (Set.finite_range s))
  have state : ∀ k i, (fun t i => MvPolynomial.aeval t (F i))^[k] s i ∈ Frac q d (3 ^ k) := fun k => by
    induction k with
    | zero => exact fun i => by simpa [Frac] using h₀ _ (Submodule.subset_span ⟨i, rfl⟩)
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', pow_succ']
      exact Frac.aeval hd ih ((hF i).trans (by omega))
  have key : ∀ k, 2 * (2 ^ k) ^ 2 ≤ d * ((A.totalDegree + B.totalDegree) * 3 ^ k) := fun k => by
    obtain ⟨u', du, eu⟩ := Frac.aeval hd (state k) (Nat.le_add_right A.totalDegree B.totalDegree)
    obtain ⟨v', -, ev⟩ := Frac.aeval hd (state k) (Nat.le_add_left B.totalDegree A.totalDegree)
    obtain ⟨hv0, G, ξ, η, hG, hmG, e⟩ := h k
    refine (IsXMulBy.pole h2 hD Nat.one_le_two_pow (v := v')
      ⟨fun e => ?_, G, ξ, η, hG, hmG, by rw [eu, ev, e]; ring⟩).trans du
    rw [e, map_zero] at ev
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (Fn a b) (RatFn a b))).2 h0)) hv0
      ev.symm
  -- `(4 / 3)ᵏ` is not bounded
  have grow : ∀ k, 3 ^ k * (k + 3) ≤ 3 * 4 ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ]; nlinarith [Nat.zero_le (3 ^ k * k)]
  simp only [← mul_assoc d] at key
  generalize d * (A.totalDegree + B.totalDegree) = c at key
  have h₁ := key (3 * c)
  have h₂ := grow (3 * c)
  rw [← pow_mul, mul_comm _ 2, pow_mul, show 2 ^ 2 = 4 by rfl] at h₁
  have : 0 < 3 ^ (3 * c) := by positivity
  nlinarith

open MvPolynomial in
/-- STATUS: Degree four is attained, by the doubling of `x` alone as `(X : Z)` from `(x : 1)`. -/
theorem exists_iterate_of_degree_four [DecidableEq (RatFn a b)] (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ (s : Fin 2 → RatFn a b) (F : Fin 2 → MvPolynomial (Fin 2) K), (∀ i, (F i).totalDegree ≤ 4) ∧
      ∀ k, IsXMulRat (2 ^ k) (aeval ((fun t i => aeval t (F i))^[k] s) (X 0 : MvPolynomial (Fin 2) K))
        (aeval ((fun t i => aeval t (F i))^[k] s) (X 1 : MvPolynomial (Fin 2) K)) := by
  refine ⟨![toRat a b (fnX a b), 1], ![xNum (C a) (C b) (X 0) (X 1), xDen (C a) (C b) (X 0) (X 1)], fun i => ?_,
    fun k => ?_⟩
  · have m : ∀ (c : K) (i j : ℕ), i + j ≤ 4 → (C c * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).totalDegree ≤ 4 :=
      fun c i j h => (totalDegree_mul _ _).trans ((add_le_add (totalDegree_mul _ _) le_rfl).trans (by simpa using h))
    have add : ∀ {p q : MvPolynomial (Fin 2) K}, p.totalDegree ≤ 4 → q.totalDegree ≤ 4 → (p + q).totalDegree ≤ 4 :=
      fun hp hq => (totalDegree_add _ _).trans (max_le hp hq)
    fin_cases i
    · convert add (add (add (m 1 4 0 le_rfl) (m (-2 * a) 2 2 le_rfl)) (m (-8 * b) 1 3 le_rfl)) (m (a ^ 2) 0 4 le_rfl)
        using 2
      simp only [xNum, Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
    · convert add (add (m 4 3 1 le_rfl) (m (4 * a) 1 3 le_rfl)) (m (4 * b) 0 4 le_rfl) using 2
      simp only [xDen, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_ofNat]; ring
  have hc : ∀ c : K, algebraMap K (RatFn a b) c = toRat a b (ofX a b (Polynomial.C c)) := fun c => by
    rw [ofX_C, ← IsScalarTower.algebraMap_apply]
  generalize hx : xIter (toRat a b (ofX a b (.C a))) (toRat a b (ofX a b (.C b))) (toRat a b (fnX a b)) = r
  have e : (fun t i => aeval t (![xNum (C a) (C b) (X 0) (X 1), xDen (C a) (C b) (X 0) (X 1)] i))^[k]
      ![toRat a b (fnX a b), 1] = ![(r k).1, (r k).2] := by
    subst hx
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i; fin_cases i <;> simp [xIter, xNum, xDen, hc, map_ofNat]
  obtain ⟨-, -, ⟨-, G, ξ, η, hG, hmG, -⟩, -⟩ := exists_isXMulBy h2 hD (m := 2 ^ k) Nat.one_le_two_pow
  rw [e, aeval_X, aeval_X, ← hx]
  refine ⟨fun h0 => (isXMul_xPoly (a := a) (b := b) h2 k).1 (IsFractionRing.injective _ (RatFn a b) ?_), G, ξ, η, hG,
    hmG, (xIter_spec hG k hmG).symm⟩
  rw [map_zero]
  exact (map_xIter ((toRat a b).comp (ofX a b)) _ _ _ k).2.trans h0

end NistP.LowerBound

namespace NistP.Curve
open NistP.LowerBound
variable (C : Curve)

/-- STATUS: On a `Curve` of order `n`, let `u` and `v ≠ 0` be functions of multiplicative depth at most `t` in `x, y` with
`u(P) = x(m P) v(P)ᵉ` at all finite points over the prime field, `e, m ≥ 1`. If `4 (e + 1) m² < n`, then `2 m² ≤ 3 · 2ᵗ`. -/
theorem two_mul_sq_le_of_points {m t e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) (hn : 4 * (e + 1) * m ^ 2 < C.n)
    {u v : Fn (-3 : C.F) C.b} (hu : u ∈ Depth (affineInputs _ _) t) (hv : v ∈ Depth (affineInputs _ _) t) (hv0 : v ≠ 0)
    (h : ∀ (P : C.Point) (x y x' y' : C.F) (hP : IsAff P x y), IsAff (m • P) x' y' →
      valueAt hP u = x' * valueAt hP v ^ e) : 2 * m ^ 2 ≤ 3 * 2 ^ t := by
  classical
  obtain ⟨S, hS, hP⟩ := C.exists_abscissas'
  refine LowerBound.two_mul_sq_le_of_points C.two_ne_zero C.disc_ne hm he hu hv hv0 S (by
    rw [mul_assoc] at hn ⊢; omega) fun x hx => ?_
  obtain ⟨y, P, hP⟩ := hP x hx
  obtain ⟨x', y', h'⟩ := exists_isAff (P := m • P) fun h0 => by
    have := Int.le_of_dvd (by omega) ((C.zsmul_eq_zero_iff hP.ne_zero m).1 (by rwa [natCast_zsmul]))
    have : m ≤ 4 * (e + 1) * m ^ 2 := by nlinarith
    omega
  exact ⟨y, P, hP, x', y', h', h P x y x' y' hP h'⟩

/-- STATUS: From `x, y`, a run of `k` doublings with Jacobian output `u / v²` that is right at all finite points over the prime field has
depth at least `2 k`, for `k ≤ 190` on P-384 and `k ≤ 258` on P-521. -/
theorem two_mul_le_depth_of_points {k t : ℕ} (hk : (C = P384 ∧ k ≤ 190) ∨ (C = P521 ∧ k ≤ 258))
    {u v : Fn (-3 : C.F) C.b} (hu : u ∈ Depth (affineInputs _ _) t) (hv : v ∈ Depth (affineInputs _ _) t) (hv0 : v ≠ 0)
    (h : ∀ (P : C.Point) (x y x' y' : C.F) (hP : IsAff P x y), IsAff (2 ^ k • P) x' y' →
      valueAt hP u = x' * valueAt hP v ^ 2) : 2 * k ≤ t := by
  have := C.two_mul_sq_le_of_points (m := 2 ^ k) (e := 2) Nat.one_le_two_pow one_le_two (by
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos hk) 2))
        (by decide +kernel)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos hk) 2))
        (by decide +kernel)) hu hv hv0 h
  refine two_mul_le_of_pow (d := 3) (j := 0) (by norm_num) ?_
  rwa [← pow_mul, mul_comm k, pow_mul] at this

open Polynomial in
/-- STATUS: The limit is real: at the points over the prime field, `x(m P)` is the value of a function of depth `bits` in `x, y`,
for every `m`, by interpolation. -/
theorem exists_depth_bits (m : ℕ) : ∃ u ∈ Depth (affineInputs (-3 : C.F) C.b) C.bits,
    ∀ (P : C.Point) (x y x' y' : C.F) (hP : IsAff P x y), IsAff (m • P) x' y' → valueAt hP u = x' := by
  classical
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  have hf : ∀ x₀ : C.F, ∃ c : C.F, ∀ (y : C.F) (P : C.Point) (x' y' : C.F), IsAff P x₀ y → IsAff (m • P) x' y' →
      x' = c := fun x₀ => by
    by_cases h : ∃ (y : C.F) (P : C.Point) (x' y' : C.F), IsAff P x₀ y ∧ IsAff (m • P) x' y'
    · obtain ⟨y₁, P₁, x₁, y₁', h₁, h₁'⟩ := h
      refine ⟨x₁, fun y P x' y' hP hP' => ?_⟩
      rcases (hP.x_eq_iff h₁).1 rfl with rfl | rfl
      · exact (hP'.unique h₁').1
      · rw [neg_nsmul] at hP'
        exact (hP'.unique h₁'.neg).1
    · exact ⟨0, fun y P x' y' hP hP' => absurd ⟨y, P, x', y', hP, hP'⟩ h⟩
  choose f hf using hf
  have inj : Set.InjOn (id : C.F → C.F) (Finset.univ : Finset C.F) := Set.injOn_id _
  refine ⟨ofX _ _ (Lagrange.interpolate Finset.univ id f), ofX_mem_depth ?_, fun P x y x' y' hP h' => ?_⟩
  · have h₁ := Lagrange.degree_interpolate_lt f inj
    rw [Finset.card_univ, ZMod.card] at h₁
    have h₂ : (Lagrange.interpolate (Finset.univ : Finset C.F) id f).natDegree ≤ C.p :=
      natDegree_le_iff_degree_le.2 h₁.le
    have := C.p_upper
    omega
  · rw [valueAt_ofX, hf x y P x' y' hP h']
    exact Lagrange.eval_interpolate_at_node f inj (Finset.mem_univ x)

end NistP.Curve
