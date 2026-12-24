import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Orders of vanishing on a field

The rules for a function `ν : F → ℤ` that is additive on products, at least the minimum on sums and zero on constants.
-/
namespace NistP.LowerBound

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- `ν` is an order of vanishing on `F` over the constants `K`; its value at `0` has no meaning. -/
structure IsOrd (K : Type*) [Field K] [Algebra K F] (ν : F → ℤ) : Prop where
  mul : ∀ {f g : F}, f ≠ 0 → g ≠ 0 → ν (f * g) = ν f + ν g
  add : ∀ {f g : F}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν f) (ν g) ≤ ν (f + g)
  const : ∀ {c : K}, c ≠ 0 → ν (algebraMap K F c) = 0

/-- `z` has the value `c`. -/
def HasVal (ν : F → ℤ) (z : F) (c : K) : Prop := z - algebraMap K F c = 0 ∨ 0 < ν (z - algebraMap K F c)

namespace IsOrd
variable {ν : F → ℤ} (h : IsOrd K ν) {f g z w : F} {c d : K}
include h

theorem one : ν 1 = 0 := by simpa using h.const one_ne_zero

theorem neg (hf : f ≠ 0) : ν (-f) = ν f := by
  have e : ν (-1) = 0 := by simpa using h.const (neg_ne_zero.2 one_ne_zero)
  rw [← neg_one_mul, h.mul (by simp) hf, e, zero_add]

theorem inv (hf : f ≠ 0) : ν f⁻¹ = -ν f := by
  have := h.mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, h.one] at this
  omega

theorem div (hf : f ≠ 0) (hg : g ≠ 0) : ν (f / g) = ν f - ν g := by
  rw [div_eq_mul_inv, h.mul hf (inv_ne_zero hg), h.inv hg]; ring

theorem pow (hf : f ≠ 0) (n : ℕ) : ν (f ^ n) = n * ν f := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul (pow_ne_zero n hf) hf, ih]; push_cast; ring

theorem zpow (hf : f ≠ 0) (n : ℤ) : ν (f ^ n) = n * ν f := by
  cases n with
  | ofNat n => simpa using h.pow hf n
  | negSucc n => rw [zpow_negSucc, h.inv (pow_ne_zero _ hf), h.pow hf, Int.negSucc_eq]; push_cast; ring

theorem add_of_lt (hf : f ≠ 0) (hg : g = 0 ∨ ν f < ν g) : f + g ≠ 0 ∧ ν (f + g) = ν f := by
  by_cases g0 : g = 0
  · simp [g0, hf]
  have hg := hg.resolve_left g0
  have hs : f + g ≠ 0 := fun e => by
    rw [eq_neg_of_add_eq_zero_right e, h.neg hf] at hg
    omega
  have h₁ := h.add hf g0 hs
  have h₂ := h.add hs (neg_ne_zero.2 g0) (by simpa using hf)
  rw [add_neg_cancel_right, h.neg g0] at h₂
  exact ⟨hs, by omega⟩

theorem comp {F' : Type*} [Field F'] [Algebra K F'] (φ : F' →ₐ[K] F) : IsOrd K fun z => ν (φ z) where
  mul hf hg := by rw [map_mul, h.mul (by simpa) (by simpa)]
  add hf hg hs := by
    rw [map_add]; exact h.add (by simpa) (by simpa) (fun e => hs ((map_eq_zero_iff φ (RingHom.injective φ.toRingHom)).1 (by rw [map_add]; exact e)))
  const hc := by rw [φ.commutes, h.const hc]

private theorem pos_add (hf : f = 0 ∨ 0 < ν f) (hg : g = 0 ∨ 0 < ν g) : f + g = 0 ∨ 0 < ν (f + g) := by
  by_cases f0 : f = 0
  · simpa [f0] using hg
  by_cases g0 : g = 0
  · simpa [g0] using hf
  by_cases s0 : f + g = 0
  · exact .inl s0
  have := h.add f0 g0 s0
  have := hf.resolve_left f0
  have := hg.resolve_left g0
  exact .inr (by omega)

private theorem pos_mul (hf : f = 0 ∨ 0 < ν f) (hg : g = 0 ∨ 0 ≤ ν g) : f * g = 0 ∨ 0 < ν (f * g) := by
  by_cases f0 : f = 0
  · simp [f0]
  by_cases g0 : g = 0
  · simp [g0]
  have := h.mul f0 g0
  have := hf.resolve_left f0
  have := hg.resolve_left g0
  exact .inr (by omega)

theorem val_ne (hz : HasVal ν z c) (hc : c ≠ 0) : z ≠ 0 ∧ ν z = 0 := by
  have := h.add_of_lt (f := algebraMap K F c) (g := z - algebraMap K F c) (by simpa) (by rwa [h.const hc])
  rwa [add_sub_cancel, h.const hc] at this

theorem val_nonneg (hz : HasVal ν z c) : z = 0 ∨ 0 ≤ ν z := by
  by_cases hc : c = 0
  · subst hc
    simp only [HasVal, map_zero, sub_zero] at hz
    exact hz.imp_right le_of_lt
  · exact .inr (h.val_ne hz hc).2.ge

omit h in
theorem val_const (c : K) : HasVal ν (algebraMap K F c) c := .inl (sub_self _)

theorem val_add (hz : HasVal ν z c) (hw : HasVal ν w d) : HasVal ν (z + w) (c + d) := by
  have := h.pos_add hz hw
  rwa [sub_add_sub_comm, ← map_add] at this

theorem val_mul (hz : HasVal ν z c) (hw : HasVal ν w d) : HasVal ν (z * w) (c * d) := by
  have := h.pos_add (h.pos_mul hz (h.val_nonneg hw)) (h.pos_mul hw (h.val_nonneg (val_const c)))
  have e : (z - algebraMap K F c) * w + (w - algebraMap K F d) * algebraMap K F c
      = z * w - algebraMap K F (c * d) := by rw [map_mul]; ring
  rwa [e] at this

theorem val_sub (hz : HasVal ν z c) (hw : HasVal ν w d) : HasVal ν (z - w) (c - d) := by
  have := h.val_add hz (h.val_mul (val_const (-1)) hw)
  simpa [sub_eq_add_neg] using this

theorem val_inv (hz : HasVal ν z c) (hc : c ≠ 0) : HasVal ν z⁻¹ c⁻¹ := by
  obtain ⟨z0, hν⟩ := h.val_ne hz hc
  have c0 : algebraMap K F c ≠ 0 := by simpa
  have := h.pos_mul hz (g := -(z * algebraMap K F c)⁻¹) (.inr (by
    rw [h.neg (by simp [z0, hc]), h.inv (mul_ne_zero z0 c0), h.mul z0 c0, hν, h.const hc]; simp))
  have e : (z - algebraMap K F c) * -(z * algebraMap K F c)⁻¹ = z⁻¹ - algebraMap K F c⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rwa [e] at this

theorem val_div (hz : HasVal ν z c) (hw : HasVal ν w d) (hd : d ≠ 0) : HasVal ν (z / w) (c / d) := by
  simpa [div_eq_mul_inv] using h.val_mul hz (h.val_inv hw hd)

theorem val_pow (hz : HasVal ν z c) (n : ℕ) : HasVal ν (z ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using val_const (ν := ν) (1 : K)
  | succ n ih => simpa [pow_succ] using h.val_mul ih hz

theorem val_aeval (hz : HasVal ν z c) (p : K[X]) : HasVal ν (aeval z p) (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using h.val_add hp hq
  | monomial n s => simpa [aeval_monomial, eval_monomial] using h.val_mul (val_const s) (h.val_pow hz n)

/-- At a zero of `z - c` the order of a polynomial in `z` counts the root `c`. -/
theorem aeval_of_pos (h0 : z - algebraMap K F c ≠ 0) (hz : 0 < ν (z - algebraMap K F c)) {p : K[X]} (hp : p ≠ 0) :
    ν (aeval z p) = p.rootMultiplicity c * ν (z - algebraMap K F c) := by
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  obtain ⟨q0, hν⟩ := h.val_ne (h.val_aeval (.inr hz) q) (fun r => hq (dvd_iff_isRoot.2 r))
  conv_lhs => rw [e]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, h.mul (pow_ne_zero _ h0) q0, h.pow h0, hν, add_zero]

/-- At a pole of `z` the order of a polynomial in `z` counts its degree. -/
theorem aeval_of_neg (h0 : z ≠ 0) (hz : ν z < 0) {p : K[X]} (hp : p ≠ 0) :
    aeval z p ≠ 0 ∧ ν (aeval z p) = p.natDegree * ν z := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hq : p.divX = 0
  · rw [divX_eq_zero_iff] at hq
    have hc : p.coeff 0 ≠ 0 := fun r => hp (by rw [hq, r, map_zero])
    rw [← hn, hq, aeval_C, natDegree_C, h.const hc]
    exact ⟨by simpa, by simp⟩
  have hd : p.divX.natDegree + 1 = n := by
    have := natDegree_divX_eq_natDegree_tsub_one (p := p)
    have : p.natDegree ≠ 0 := fun r => hq (divX_eq_zero_iff.2 (eq_C_of_natDegree_eq_zero r))
    omega
  obtain ⟨q0, hν⟩ := ih _ (by omega) hq rfl
  have e : aeval z p = aeval z p.divX * z + algebraMap K F (p.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add p]
    rw [map_add, map_mul, aeval_X, aeval_C]
  have m : ν (aeval z p.divX * z) = n * ν z := by rw [h.mul q0 h0, hν, ← hd]; push_cast; ring
  have := h.add_of_lt (mul_ne_zero q0 h0) (g := algebraMap K F (p.coeff 0)) (by
    by_cases hc : p.coeff 0 = 0
    · simp [hc]
    · rw [h.const hc, m, ← hd]; right; push_cast; nlinarith [Int.natCast_nonneg p.divX.natDegree])
  rwa [← e, m] at this

end IsOrd

/-- An order on a domain extends to the field of fractions. -/
theorem exists_isOrd_extend {R : Type*} [CommRing R] [IsDomain R] [Algebra K R] [Algebra R F] [IsScalarTower K R F]
    [IsFractionRing R F] (ν₀ : R → ℤ) (mul : ∀ {f g : R}, f ≠ 0 → g ≠ 0 → ν₀ (f * g) = ν₀ f + ν₀ g)
    (add : ∀ {f g : R}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν₀ f) (ν₀ g) ≤ ν₀ (f + g))
    (const : ∀ {c : K}, c ≠ 0 → ν₀ (algebraMap K R c) = 0) :
    ∃ ν : F → ℤ, IsOrd K ν ∧ ∀ f : R, f ≠ 0 → ν (algebraMap R F f) = ν₀ f := by
  have inj := IsFractionRing.injective R F
  have exists_parts_fn : ∀ z : F, ∃ f g : R, g ≠ 0 ∧ z * algebraMap R F g = algebraMap R F f := fun z => by
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have g0 := nonZeroDivisors.ne_zero hg
    exact ⟨f, g, g0, div_mul_cancel₀ _ (by simpa using g0)⟩
  choose N D hD hND using exists_parts_fn
  have hN : ∀ {z : F}, z ≠ 0 → N z ≠ 0 := fun {z} hz r => by
    have := hND z
    rw [r, map_zero] at this
    exact mul_ne_zero hz (by simpa using hD z) this
  have key : ∀ {z : F} {f g : R}, z ≠ 0 → g ≠ 0 → z * algebraMap R F g = algebraMap R F f →
      ν₀ (N z) - ν₀ (D z) = ν₀ f - ν₀ g := fun {z f g} hz hg e => by
    have hf : f ≠ 0 := fun r => by
      rw [r, map_zero] at e
      exact mul_ne_zero hz (by simpa using hg) e
    have e' : N z * g = f * D z := inj (by rw [map_mul, map_mul, ← e, ← hND z]; ring)
    have h₁ := mul (hN hz) hg
    rw [e', mul hf (hD z)] at h₁
    omega
  have one : ν₀ 1 = 0 := by simpa using const one_ne_zero
  have base : ∀ f : R, f ≠ 0 → ν₀ (N (algebraMap R F f)) - ν₀ (D (algebraMap R F f)) = ν₀ f := fun f hf => by
    rw [key (f := f) (g := 1) (by simpa) one_ne_zero (by simp), one, sub_zero]
  refine ⟨fun z => ν₀ (N z) - ν₀ (D z), ⟨fun {f g} hf hg => ?_, fun {f g} hf hg hs => ?_, fun {c} hc => ?_⟩, base⟩
  · rw [key (f := N f * N g) (g := D f * D g) (mul_ne_zero hf hg) (mul_ne_zero (hD f) (hD g))
      (by rw [map_mul, map_mul, ← hND f, ← hND g]; ring), mul (hN hf) (hN hg), mul (hD f) (hD g)]
    ring
  · have e : (f + g) * algebraMap R F (D f * D g) = algebraMap R F (N f * D g + N g * D f) := by
      rw [map_add, map_mul, map_mul, map_mul, ← hND f, ← hND g]; ring
    have hs' : N f * D g + N g * D f ≠ 0 := fun r => by
      rw [r, map_zero] at e
      exact mul_ne_zero hs (by simp [hD]) e
    have := add (mul_ne_zero (hN hf) (hD g)) (mul_ne_zero (hN hg) (hD f)) hs'
    rw [mul (hN hf) (hD g), mul (hN hg) (hD f)] at this
    rw [key hs (mul_ne_zero (hD f) (hD g)) e, mul (hD f) (hD g)]
    omega
  · have c0 : algebraMap K R c ≠ 0 := by simpa
    rw [IsScalarTower.algebraMap_apply K R F, base _ c0, const hc]

end NistP.LowerBound
