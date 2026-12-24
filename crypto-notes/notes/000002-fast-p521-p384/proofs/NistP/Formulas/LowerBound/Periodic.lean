import NistP.Formulas.LowerBound.PeriodicState
import NistP.Formulas.LowerBound.PlacesCurve
import NistP.Formulas.LowerBound.NoQuadratic
import NistP.Formulas.LowerBound.PeriodicWitness

/-!
# Homogeneous runs of doublings on one curve: four values a doubling, and five

The model is in `NistP.Formulas.LowerBound.PeriodicDefs`: one fixed curve, whose constants and equation are free; every
doubling reduces one value of each of `n` classes; a value is a function of the point times a positive power of one scale
`Z`, and a sum of products of two values of any age. The scale goes to `ψ Z ^ D`. It counts if it is one of the classes; a
program in which `Z` is a factor of no value but `Z'` pays for it on top of the `n` reductions. A step may give `2 P` or `-2 P`. The
run is right as an identity of functions on the curve.

**The results.** If some quotient of values in which the scale cancels is not a constant, four values are needed. On a
curve without a rational point of order two, five are needed if `x` is a quotient of two forms in the values, or if
`a ≠ 0` and `x Z²` is a combination of values. If `a b ≠ 0`, five are needed on any curve when `x Z²` and the factor `v` of
`Z' = v Z` are combinations of values. Five are enough. Under the first condition alone, four values on a curve without a
rational point of order two give a function `u = Y² / X³`, not a constant, whose doubling has the form that `y² / x³` has
for `j = 0`.

**The proof.** The values known span a surface whose degree, counted with the degree of the map onto it (the energy), a
step doubles at most and a period multiplies
by `4 D ≥ 16`. With four values every step doubles it. This forces the weights `1, 1, 2, 2`, which would split the doubling
into two quadratic maps, or `2, 3, 4, 6` with the steps of the program for `j = 0` (`Run.Sorted.shape`).

**Not covered.** Reduced values of mixed weight (factors may mix weights: the doublings in seven multiplications, reduced six
times, are covered), several independent scales, steps that change from one doubling to the next, division, unreduced
factors. Both witnesses for five give the point up to sign only (by parity, not in Lean). Whether five values in all can
also give `y` as a quotient of two forms is open; six do (the tangent run with `Z`, by count). That the function of `exists_lattes_of_four_values` makes the curve isogenous to one with `j = 0` is argued by hand
only.
-/
namespace NistP.LowerBound

universe u

variable {k : Type u} [Field k] {a b : k} (h2 : (2 : k) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
  [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b} (hσ : IsDoublingX σ)
  {ι : Type*} [Fintype ι] {R : Run σ ι} (hR : R.Computes)
include h2 hD hσ hR

omit h2 hD hσ hR in
theorem IsDoubling.isDoublingX (h : IsDoubling σ) : IsDoublingX σ := let ⟨G, h₁, h₂⟩ := h; ⟨G, _, h₁, h₂⟩

omit h2 hD hR in
private theorem sign_cases : IsDoubling σ ∨ ∃ τ ω : RatFn a b →ₐ[k] RatFn a b, IsDoubling τ ∧
    ω (ratX a b) = ratX a b ∧ ω (ratY a b) = -ratY a b ∧ (∀ f, ω (ω f) = f) ∧ ∀ f, σ f = τ (ω f) := by
  obtain ⟨G, η, hG, h⟩ := hσ
  have e : σ (ratY a b) ^ 2 = η ^ 2 := by
    have c : ∀ c, σ (cst a b c) = cst a b c := fun c => algebraMap_ratFn (a := a) (b := b) c ▸ σ.commutes c
    rw [h.eqn, ← map_pow, ratY_sq, map_add, map_add, map_mul, map_pow, c, c]
    rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact .inl ⟨G, hG, e ▸ h⟩
  obtain ⟨ω, ωx, ωy⟩ := exists_conj (a := a) (b := b)
  have inv : ∀ f, ω (ω f) = f := fun f => RingHom.congr_fun (ringHom_ext' (φ := (ω.comp ω).toRingHom)
    (ψ := RingHom.id _) (fun c => algebraMap_ratFn (a := a) (b := b) c ▸ (ω.comp ω).commutes c)
    (by simp [ωx]) (by simp [ωy])) f
  exact .inr ⟨σ.comp ω, ω, ⟨G, hG, by simpa [ωx, ωy, e] using h⟩, ωx, ωy, inv, fun f => by simp [inv]⟩

omit hR in
private theorem places : ∃ E : Places.{u} σ, (∀ f, Transcendental k f → ∃ Q, E.ord Q f ≠ 0) ∧
    (a ≠ 0 → b ≠ 0 → ∃ Q, E.ord Q (ratX a b) = 1 ∧ E.ord (E.dbl Q) (ratX a b) = 0) ∧
    ∀ Q (c : k), (3 : ℤ) ∣ E.ord Q (ratX a b - algebraMap k _ c) → E.ord Q (ratX a b - algebraMap k _ c) = 0 := by
  rcases sign_cases hσ with h | ⟨τ, ω, h, ωx, ωy, -, e⟩
  · obtain ⟨E, h₁, h₂, h₃, -⟩ := exists_places h2 hD h
    exact ⟨E, h₁, h₂, h₃⟩
  obtain ⟨E, h₁, h₂, h₃, neg, h₄⟩ := exists_places h2 hD h
  refine ⟨{ E with
    dbl := fun Q => neg (E.dbl Q)
    card_fiber := fun Q => by
      rw [← E.card_fiber (neg.symm Q)]
      congr 1
      ext; simp [Equiv.eq_symm_apply]
    ord_map := fun Q f hf => by rw [e, E.ord_map Q ((map_ne_zero ω).2 hf), h₄ ω ωx ωy _ _ hf] }, h₁, fun ha hb => ?_, h₃⟩
  obtain ⟨Q, hQ, h0⟩ := h₂ ha hb
  exact ⟨Q, hQ, by rw [← h0]; simpa [ωx] using (h₄ ω ωx ωy (E.dbl Q) _ ratX_ne_zero).symm⟩

omit h2 hD hσ hR [DecidableEq (RatFn a b)] [Fintype ι] in
private theorem orders_differ (E : Places σ) (h : ∀ f, Transcendental k f → ∃ Q, E.ord Q f ≠ 0) (hm : R.Moves) :
    ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q := by
  obtain ⟨j, l, ht⟩ := hm
  obtain ⟨Q, hQ⟩ := h _ ht
  rw [E.ord_div Q (pow_ne_zero _ (R.val_ne j)) (pow_ne_zero _ (R.val_ne l)), E.ord_pow Q (R.val_ne j),
    E.ord_pow Q (R.val_ne l), sub_ne_zero] at hQ
  exact ⟨j, l, Q, fun e => hQ (by unfold Run.o at e; exact_mod_cast e)⟩

/-- STATUS: On an elliptic curve in characteristic not 2, a homogeneous periodic run of doublings, in which some quotient
of values without the scale is not a constant, multiplies the weights by `D ≥ 4` and reduces `n` values a doubling
with `4 D ≤ 2ⁿ`, so at least four. -/
theorem four_le_values (hm : R.Moves) : 4 ≤ R.D ∧ 4 * R.D ≤ 2 ^ Fintype.card ι ∧ 4 ≤ Fintype.card ι := by
  obtain ⟨E, h, -⟩ := places h2 hD hσ
  exact Run.four_le_card hR (orders_differ E h hm)

/-- STATUS: If `a b ≠ 0`, the x-coordinate `x Z²` is a combination of values, and so is the factor `v` in `Z' = v Z`, the run
reduces at least five values a doubling. -/
theorem five_le_values_of_abscissa (ha : a ≠ 0) (hb : b ≠ 0) (hx : ratX a b ∈ R.level 2)
    (hψ : R.ψ ∈ R.level (R.D - 1)) : 5 ≤ Fintype.card ι := by
  obtain ⟨E, -, h, -⟩ := places h2 hD hσ
  obtain ⟨Q, h₁, h₀⟩ := h ha hb
  exact Run.five_le_card hR hx ratX_ne_zero (h₁ ▸ odd_one) (h₀ ▸ Even.zero) (.inl hψ)

variable (hroot : ∀ e : k, e ^ 3 + a * e + b ≠ 0)
include hroot

omit hR hD in
private theorem noQuadratic : NoQuadratic σ := fun z A B C hne h => by
  rcases sign_cases hσ with h' | ⟨τ, ω, h', -, -, inv, e⟩
  · exact exists_eq_of_quadratic h2 hroot h' hne h
  · rw [e, e, e] at h
    obtain ⟨z', rfl⟩ := exists_eq_of_quadratic h2 hroot h' (by simpa using hne) h
    exact ⟨ω z', by rw [e, inv]⟩

/-- STATUS: On a curve with `a ≠ 0` and no rational point of order two, five values are needed if the x-coordinate `x Z²` is a
combination of values, however the scale is updated. -/
theorem five_le_values_of_odd (ha : a ≠ 0) (hx : ratX a b ∈ R.level 2) : 5 ≤ Fintype.card ι := by
  obtain ⟨E, -, h, -⟩ := places h2 hD hσ
  obtain ⟨Q, h₁, h₀⟩ := h ha (by simpa using hroot 0)
  exact Run.five_le_card hR hx ratX_ne_zero (h₁ ▸ odd_one) (h₀ ▸ Even.zero) (.inr (noQuadratic h2 hσ hroot))

/-- STATUS: On a curve with no rational point of order two, five values are needed if the x-coordinate is a quotient of two
forms of one weight in the values. -/
theorem five_le_values_of_determines (hx : R.Determines (ratX a b)) : 5 ≤ Fintype.card ι := by
  obtain ⟨E, h, -, h3⟩ := places h2 hD hσ
  obtain ⟨Q, hQ⟩ := h _ transcendental_ratX
  exact Run.five_le_card_of_determines hR (noQuadratic h2 hσ hroot) hx
    (fun c e => transcendental_ratX (e ▸ isAlgebraic_algebraMap c)) hQ h3

/-- STATUS: On a curve with no rational point of order two, a run with four values, in which some quotient without the
scale is not a constant, has two values `X, Y` of weights in the ratio `2 : 3` such that `u = Y² / X³` is not a constant and
`u(2 P) = (γ u² + δ u + ε)² / (α + β u)³` in lowest terms and of degree four, as
`y² / x³` does for `j = 0`. -/
theorem exists_lattes_of_four_values (hm : R.Moves) (hn : Fintype.card ι = 4) :
    ∃ j l u, 2 * R.wt j = 3 * R.wt l ∧ u = R.val j ^ 2 / R.val l ^ 3 ∧ Transcendental k u ∧ ∃ α β γ δ ε : k, β ≠ 0 ∧ γ ≠ 0 ∧
      γ * α ^ 2 - δ * α * β + ε * β ^ 2 ≠ 0 ∧
      σ u * (α • 1 + β • u) ^ 3 = (γ • u ^ 2 + δ • u + ε • 1) ^ 2 := by
  obtain ⟨E, h, -⟩ := places h2 hD hσ
  exact Run.exists_lattes_of_four hR (orders_differ E h hm) (noQuadratic h2 hσ hroot) hn

end NistP.LowerBound

namespace NistP.Curve
open LowerBound

/-- STATUS: On P-384 and P-521, among homogeneous periodic runs of doublings that hold the x-coordinate `x Z²` or give `x`
as a quotient of two forms, the least number of values reduced a doubling is five. The scale counts if it is one of the
values. -/
theorem isLeast_five_values (C : Curve) [DecidableEq (RatFn (-3 : C.F) C.b)]
    {σ : RatFn (-3 : C.F) C.b →ₐ[C.F] RatFn (-3 : C.F) C.b} (hσ : IsDoublingX σ) :
    IsLeast {n | ∃ R : Run σ (Fin n), R.Computes ∧ (ratX _ _ ∈ R.level 2 ∨ R.Determines (ratX _ _))} 5 := by
  obtain ⟨h2, -, ha, -, hD, hroot⟩ := C.periodic_premises
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hx, -⟩ := exists_run_five_x h2 hσ
    exact ⟨R, hR, .inl hx⟩
  · rintro n ⟨R, hR, hx | hx⟩
    · simpa using five_le_values_of_odd h2 hD hσ hR hroot ha hx
    · simpa using five_le_values_of_determines h2 hD hσ hR hroot hx

end NistP.Curve
