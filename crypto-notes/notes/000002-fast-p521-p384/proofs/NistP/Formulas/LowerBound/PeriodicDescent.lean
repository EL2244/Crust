import NistP.Formulas.LowerBound.PeriodicGrowth
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Descent through the doubling, and some algebra for programs with four values
-/
namespace NistP.LowerBound

open Function

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F}

namespace Places
variable (E : Places σ)

/-- A function that is a pull-back of a pull-back, and so on without end, has no zero and no pole. -/
theorem ord_eq_zero_of_descent {S : Set F} (h : ∀ f ∈ S, ∃ g ∈ S, σ g = f) {f : F} (hf : f ∈ S) (h0 : f ≠ 0)
    (Q : E.P) : E.ord Q f = 0 := by
  have fin : ∀ {f : F}, f ≠ 0 → (support fun Q => |(E.ord Q f : ℝ)|).Finite := fun hf =>
    (Run.finite_cast E hf).subset fun Q hQ h => hQ (by simp only [h, abs_zero])
  have key : ∀ r : ℕ, ∀ f ∈ S, f ≠ 0 → (∃ Q, E.ord Q f ≠ 0) → (4 : ℝ) ^ r ≤ ∑ᶠ Q, |(E.ord Q f : ℝ)| := by
    intro r
    induction r with
    | zero =>
      rintro f - hf ⟨Q, hQ⟩
      refine le_trans ?_ (single_le_finsum Q (fin hf) fun _ => abs_nonneg _)
      exact_mod_cast Int.one_le_abs hQ
    | succ r ih =>
      rintro f hf h0 ⟨Q, hQ⟩
      obtain ⟨g, hg, rfl⟩ := h f hf
      have g0 : g ≠ 0 := (map_ne_zero σ).1 h0
      simp only [E.ord_map _ g0] at hQ ⊢
      rw [finsum_comp_of_fiber E.card_fiber (fin g0), pow_succ]
      linarith [ih g hg g0 ⟨_, hQ⟩]
  by_contra hQ
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (∑ᶠ Q, |(E.ord Q f : ℝ)|) (by norm_num : (1 : ℝ) < 4)
  exact absurd (key r f hf h0 ⟨Q, hQ⟩) (not_le.2 hr)

theorem min_le_ord (Q : E.P) {a b : k} {p q : F} (h : a • p + b • q ≠ 0) :
    min (E.ord Q p) (E.ord Q q) ≤ E.ord Q (a • p + b • q) := by
  obtain ⟨s, hs, l⟩ := E.exists_le_of_mem_span Q (S := {p, q}) (Submodule.mem_span_pair.2 ⟨a, b, rfl⟩) h
  rcases hs with rfl | rfl
  exacts [min_le_of_left_le l, min_le_of_right_le l]

theorem aeval_ne_zero (Q : E.P) {u : F} (hu : u ≠ 0) (h : 0 < E.ord Q u) {p : Polynomial k} (hp : p ≠ 0) :
    Polynomial.aeval u p ≠ 0 := by
  have nn : ∀ q : Polynomial k, Polynomial.aeval u q ≠ 0 → 0 ≤ E.ord Q (Polynomial.aeval u q) := fun q hq => by
    obtain ⟨_, ⟨n, rfl⟩, l⟩ := E.exists_le_of_mem_span Q (S := Set.range fun n : ℕ => u ^ n)
      (f := Polynomial.aeval u q) (by
        rw [Polynomial.aeval_eq_sum_range]
        exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)) hq
    rw [E.ord_pow Q hu] at l
    exact le_trans (by positivity) l
  induction p using Polynomial.recOnHorner with
  | M0 => exact absurd rfl hp
  | MC p a h0 ha _ =>
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    rw [map_add, Polynomial.aeval_C, add_comm, map_mul, Polynomial.aeval_X]
    refine (E.ord_add_of_lt Q ((map_ne_zero _).2 ha) fun hq => ?_).1
    have := nn q (right_ne_zero_of_mul hq)
    rw [E.ord_const Q ha, E.ord_mul Q hu (right_ne_zero_of_mul hq)]
    omega
  | MX p h0 ih =>
    rw [map_mul, Polynomial.aeval_X]
    exact mul_ne_zero (ih h0) hu

theorem transcendental_of_ord (Q : E.P) {u : F} (hu : u ≠ 0) (h : E.ord Q u ≠ 0) : Transcendental k u := by
  intro ha
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨p, hp, e⟩ := ha.inv
    refine E.aeval_ne_zero Q (inv_ne_zero hu) ?_ hp e
    rw [← one_div, E.ord_div Q one_ne_zero hu, E.ord_one]
    omega
  · obtain ⟨p, hp, e⟩ := ha
    exact E.aeval_ne_zero Q hu h hp e

end Places

/-- The quotients of weight zero of one stage are rational functions of those of the next. -/
theorem adjoin_le_next {x₀ x₁ x₂ y₁ y₂ : F} {κ l κ' l' : k} (h₀ : x₀ ≠ 0) (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0)
    (hy : y₁ ≠ 0) (hl : l ≠ 0) (hκ : κ' ≠ 0) (ex : x₂ = κ • x₁ ^ 2 + l • (y₁ * x₀))
    (ey : y₂ = κ' • y₁ ^ 2 + l' • (x₂ * x₁)) :
    IntermediateField.adjoin k {x₁ / x₀ ^ 2, y₁ / (x₀ * x₁)}
      ≤ IntermediateField.adjoin k {x₂ / x₁ ^ 2, y₂ / (x₁ * x₂)} := by
  set K := IntermediateField.adjoin k {x₂ / x₁ ^ 2, y₂ / (x₁ * x₂)}
  have hU : x₂ / x₁ ^ 2 ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hT : y₂ / (x₁ * x₂) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have c := K.algebraMap_mem
  have hl' : algebraMap k F l ≠ 0 := (map_ne_zero _).2 hl
  have hκ' : algebraMap k F κ' ≠ 0 := (map_ne_zero _).2 hκ
  simp only [Algebra.smul_def] at ex ey
  have a : y₁ * x₀ / x₁ ^ 2 ∈ K := by
    convert div_mem (sub_mem hU (c κ)) (c l) using 1
    rw [ex]; field_simp; ring
  have b : y₁ ^ 2 / x₁ ^ 3 ∈ K := by
    convert mul_mem (div_mem (sub_mem hT (c l')) (c κ')) hU using 1
    rw [ey]; field_simp; ring
  have u : x₁ / x₀ ^ 2 ∈ K := by
    convert div_mem b (pow_mem a 2) using 1
    field_simp
  rw [IntermediateField.adjoin_le_iff]
  rintro f (rfl | rfl)
  · exact u
  · have e : y₁ / (x₀ * x₁) = y₁ * x₀ / x₁ ^ 2 * (x₁ / x₀ ^ 2) := by field_simp
    exact e ▸ mul_mem a u

/-- A quadratic form in two values. -/
def quad (p : Fin 3 → k) (r s : F) : F := p 0 • r ^ 2 + p 1 • (r * s) + p 2 • s ^ 2

theorem quad_div (p : Fin 3 → k) (r : F) {s : F} (hs : s ≠ 0) : quad p (r / s) 1 = quad p r s / s ^ 2 := by
  simp only [quad, Algebra.smul_def]; field_simp

theorem map_quad (p : Fin 3 → k) (r : F) : σ (quad p r 1) = quad p (σ r) 1 := by simp [quad]

theorem quad_const (p : Fin 3 → k) (c : k) :
    quad p (algebraMap k F c) 1 = algebraMap k F (p 0 * c ^ 2 + p 1 * c + p 2) := by
  simp [quad, Algebra.smul_def]

/-- No field lies between the functions and their pull-backs at a distance of two from these. -/
def NoQuadratic (σ : F →ₐ[k] F) : Prop :=
  ∀ z A B C : F, ¬(A = 0 ∧ B = 0 ∧ C = 0) → σ A * z ^ 2 + σ B * z + σ C = 0 → ∃ z', σ z' = z

theorem NoQuadratic.const_or (h : NoQuadratic σ) {p q : Fin 3 → k} {t z : F} (hq : quad q z 1 ≠ 0)
    (e : σ t * quad q z 1 = quad p z 1) : (∃ c, t = algebraMap k F c) ∨ ∃ z', σ z' = z := by
  by_cases h0 : ∀ i, q i • t - algebraMap k F (p i) = 0
  · obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra hq'
      push Not at hq'
      exact hq (by simp [quad, hq'])
    refine .inl ⟨p i / q i, ?_⟩
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hi), mul_comm, ← Algebra.smul_def, sub_eq_zero.1 (h0 i)]
  · refine .inr (h z (q 0 • t - algebraMap k F (p 0)) (q 1 • t - algebraMap k F (p 1))
      (q 2 • t - algebraMap k F (p 2)) (fun h' => h0 fun i => by fin_cases i; exacts [h'.1, h'.2.1, h'.2.2]) ?_)
    simp only [quad, Algebra.smul_def] at e
    simp only [map_sub, Algebra.smul_def, map_mul, AlgHom.commutes]
    linear_combination e

/-- The doubling of a quotient is no composite of two quadratic maps. -/
theorem NoQuadratic.ord_eq_zero (h : NoQuadratic σ) (E : Places σ) {p q p' q' : Fin 3 → k} {r ρ : F} (hr : r ≠ 0)
    (hq : quad q r 1 ≠ 0) (e : ρ * quad q r 1 = quad p r 1) (hq' : quad q' ρ 1 ≠ 0)
    (e' : σ r * quad q' ρ 1 = quad p' ρ 1) (Q : E.P) : E.ord Q r = 0 := by
  by_contra hQ
  refine hQ (E.ord_eq_zero_of_descent (S := {r | r ≠ 0 ∧ (∃ Q, E.ord Q r ≠ 0) ∧ quad q r 1 ≠ 0 ∧
    ∃ ρ, ρ * quad q r 1 = quad p r 1 ∧ quad q' ρ 1 ≠ 0 ∧ σ r * quad q' ρ 1 = quad p' ρ 1}) ?_
    ⟨hr, ⟨Q, hQ⟩, hq, ρ, e, hq', e'⟩ hr Q)
  rintro r ⟨hr, ⟨Q, hQ⟩, hq, ρ, e, hq', e'⟩
  have nc : ∀ c, r ≠ algebraMap k F c := by
    rintro c rfl
    exact hQ (E.ord_const Q ((map_ne_zero _).1 hr))
  obtain ⟨ρ', rfl⟩ := (h.const_or hq' e').resolve_left fun ⟨c, hc⟩ => nc c hc
  obtain ⟨r', rfl⟩ := (h.const_or hq e).resolve_left (by
    rintro ⟨c, rfl⟩
    rw [AlgHom.commutes, quad_const] at hq' e'
    rw [quad_const, ← eq_div_iff hq', ← map_div₀, ← σ.commutes] at e'
    exact nc _ (σ.injective e'))
  have r0 : r' ≠ 0 := (map_ne_zero σ).1 hr
  rw [← map_quad] at hq hq'
  rw [← map_quad, ← map_quad, ← map_mul] at e e'
  exact ⟨r', ⟨r0, ⟨_, by rwa [E.ord_map Q r0] at hQ⟩, (map_ne_zero σ).1 hq, ρ', σ.injective e,
    (map_ne_zero σ).1 hq', σ.injective e'⟩, rfl⟩

end NistP.LowerBound
