import NistP.Formulas.LowerBound.Levels
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The depth of `x(m P)` for any multiplier `m`

The model is that of `NistP.Formulas.LowerBound.Levels`. A numerator of `x(m P)` of depth `t` in `x, y`, over any
denominator that needs no division, has `2 m² ≤ 3 · 2ᵗ`, so `t > 2 log₂ m - 0.59`. This covers division-free
windows, ladders and tables of multiples of `P` that are right as identities of functions, `m` being the integer
that the chain computes. The bound is attained for every `m` (`exists_depth_iff`). The construction uses about
`m²` multiplications (not counted here): the model does not bound the multiplications of a level.

**The proof.** `x(m P) = A(x) / B(x)` in lowest terms with `deg A = m²` and `deg B < m²`. This is shown without
division polynomials: `x(Q + P)` and `x(Q - P)` are the roots of a quadratic whose coefficients are forms in `x(Q)`
and `x(P)` without a common zero, so `deg A₊ + deg A₋ = 2 deg A + 2` (the parallelogram law for degrees; compare
Silverman, *The Arithmetic of Elliptic Curves*, VIII.6.2).

**Not covered.** Division, so tables made affine by an inversion and states with slopes (see
`NistP.Formulas.LowerBound.Quotients`); points that are no multiples
of `P`; branches; and, over a finite field, `m²` near the number of points or above, where an identity at all points need
not be an identity of functions. In particular the statement for points says nothing about scalars of full size.
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine

section Forms
variable {R : Type*} [CommRing R]

/-! For `x(Q) = A / B` and `x(P) = x`, the roots of `sd₀ T² - sd₁ T + sd₂` are `x(Q + P)` and `x(Q - P)`. -/

/-- The coefficient of `T²`. -/
def sd₀ (x A B : R) : R := (A - x * B) ^ 2
/-- Minus the coefficient of `T`. -/
def sd₁ (a b x A B : R) : R := 2 * (A + x * B) * (x * A + a * B) + 4 * b * B ^ 2
/-- The constant coefficient. -/
def sd₂ (a b x A B : R) : R := (x * A - a * B) ^ 2 - 4 * b * B * (A + x * B)

/-- `A₁ / B₁` and `A₂ / B₂` are the two roots. -/
def Roots (a b x A B A₁ B₁ A₂ B₂ : R) : Prop :=
  sd₀ x A B = B₁ * B₂ ∧ sd₁ a b x A B = A₁ * B₂ + A₂ * B₁ ∧ sd₂ a b x A B = A₁ * A₂

/-- `A' / B'` is a root. The condition is symmetric in `A / B` and `A' / B'`. -/
def IsRoot' (a b x A B A' B' : R) : Prop :=
  sd₀ x A B * A' ^ 2 - sd₁ a b x A B * A' * B' + sd₂ a b x A B * B' ^ 2 = 0

variable {a b x A B A₁ B₁ A₂ B₂ : R}

theorem Roots.isRoot (h : Roots a b x A B A₁ B₁ A₂ B₂) : IsRoot' a b x A₁ B₁ A B := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  simp only [IsRoot', sd₀, sd₁, sd₂] at *
  linear_combination A₁ ^ 2 * h₀ - A₁ * B₁ * h₁ + B₁ ^ 2 * h₂

theorem IsRoot'.exists_roots (h : IsRoot' a b x A B A₂ B₂) (hc : IsCoprime A₂ B₂) :
    ∃ A₁ B₁, Roots a b x A B A₁ B₁ A₂ B₂ := by
  obtain ⟨p, q, e⟩ := hc
  rw [IsRoot'] at h
  unfold Roots
  generalize sd₀ x A B = f₀, sd₁ a b x A B = f₁, sd₂ a b x A B = f₂ at h ⊢
  refine ⟨p ^ 2 * A₂ * f₂ + 2 * p * q * B₂ * f₂ + q ^ 2 * (B₂ * f₁ - A₂ * f₀),
    p ^ 2 * (A₂ * f₁ - B₂ * f₂) + 2 * p * q * A₂ * f₀ + q ^ 2 * B₂ * f₀, ?_, ?_, ?_⟩
  · linear_combination p ^ 2 * h - f₀ * (p * A₂ + q * B₂ + 1) * e
  · linear_combination -2 * p * q * h - f₁ * (p * A₂ + q * B₂ + 1) * e
  · linear_combination q ^ 2 * h - f₂ * (p * A₂ + q * B₂ + 1) * e

theorem Roots.map {S : Type*} [CommRing S] (φ : R →+* S) (h : Roots a b x A B A₁ B₁ A₂ B₂) :
    Roots (φ a) (φ b) (φ x) (φ A) (φ B) (φ A₁) (φ B₁) (φ A₂) (φ B₂) := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [sd₀] using congrArg φ h₀
  · simpa [sd₁, map_ofNat] using congrArg φ h₁
  · simpa [sd₂, map_ofNat] using congrArg φ h₂

end Forms

section Points
variable {F : Type*} [Field F] {a b : F}

/-- `(α : β)` is `x(Q)` on the projective line, unless both are zero. -/
def XIs (Q : Pt a b) (α β : F) : Prop := (Q = 0 → β = 0) ∧ ∀ x y, IsAff Q x y → α = x * β

theorem XIs.of_aff {Q : Pt a b} {x y α β : F} (h : IsAff Q x y) (e : α = x * β) : XIs Q α β :=
  ⟨fun h0 => absurd h0 h.ne_zero, fun _ _ h' => (h.unique h').1 ▸ e⟩

theorem XIs.zero (α : F) : XIs (0 : Pt a b) α 0 := ⟨fun _ => rfl, fun _ _ h => absurd rfl h.ne_zero⟩

theorem XIs.cross {Q : Pt a b} {α β γ δ : F} (h : XIs Q α β) (h' : XIs Q γ δ) : α * δ = γ * β := by
  by_cases h0 : Q = 0
  · simp [h.1 h0, h'.1 h0]
  · obtain ⟨x, y, hQ⟩ := exists_isAff h0
    rw [h.2 x y hQ, h'.2 x y hQ]; ring

variable [DecidableEq F]

theorem XIs.neg {Q : Pt a b} {α β : F} (h : XIs Q α β) : XIs (-Q) α β :=
  ⟨fun h0 => h.1 (neg_eq_zero.1 h0), fun x y h' => h.2 x (-y) (by simpa using h'.neg)⟩

theorem XIs.double {P : Pt a b} {x y : F} (hP : IsAff P x y) (c : F) :
    XIs (P + P) (c * xNum a b x 1) (c * xDen a b x 1) := by
  refine ⟨fun h0 => ?_, fun x' y' h => ?_⟩
  · have := hP.add_self_eq_zero_iff.1 h0
    rw [xDen]
    linear_combination c * (2 * y) * this - 4 * c * hP.eqn
  · have := xIter_spec hP 1 (x' := x') (y' := y') (by rwa [pow_one, two_smul])
    simp only [xIter] at this
    rw [← this]; ring

theorem XIs.roots {P Q : Pt a b} {x y α β : F} (hP : IsAff P x y) (h : XIs Q α β) :
    ∃ γ δ γ' δ', XIs (Q + P) γ δ ∧ XIs (Q - P) γ' δ' ∧ Roots a b x α β γ δ γ' δ' := by
  by_cases h0 : Q = 0
  · obtain rfl := h.1 h0
    subst h0
    refine ⟨x * α, α, x * α, α, by simpa using XIs.of_aff hP rfl,
      by simpa using (XIs.of_aff hP rfl).neg, ?_, ?_, ?_⟩ <;> simp only [sd₀, sd₁, sd₂] <;> ring
  obtain ⟨x₁, y₁, hQ⟩ := exists_isAff h0
  obtain rfl := h.2 _ _ hQ
  by_cases hx : x₁ = x
  · subst hx
    rcases (hQ.x_eq_iff hP).1 rfl with rfl | rfl
    · refine ⟨_, _, 1, 0, XIs.double hP (β ^ 2), by simpa using XIs.zero 1, ?_, ?_, ?_⟩ <;>
        simp only [sd₀, sd₁, sd₂, xNum, xDen] <;> ring
    · refine ⟨1, 0, β ^ 2 * xNum a b x₁ 1, β ^ 2 * xDen a b x₁ 1, by simpa using XIs.zero 1, ?_, ?_, ?_, ?_⟩
      · rw [sub_eq_add_neg, ← neg_add]
        exact (XIs.double hP _).neg
      all_goals simp only [sd₀, sd₁, sd₂, xNum, xDen]; ring
  · have hd := sub_ne_zero.2 hx
    have hl := div_mul_cancel₀ (y₁ - y) hd
    have hl' := div_mul_cancel₀ (y₁ - -y) hd
    have h₁ := hQ.add hP hx hl
    have h₂ := hQ.add hP.neg hx hl'
    have e := hP.eqn
    have e₁ := hQ.eqn
    generalize (y₁ - y) / (x₁ - x) = l at *
    generalize (y₁ - -y) / (x₁ - x) = l' at *
    have hm : l * l' * (x₁ - x) = x₁ ^ 2 + x₁ * x + x ^ 2 + a := mul_right_cancel₀ hd (by
      linear_combination (l' * (x₁ - x)) * hl + (y₁ - y) * hl' + e₁ - e)
    have hs : (l ^ 2 + l' ^ 2) * (x₁ - x) ^ 2 = 2 * (x₁ ^ 3 + a * x₁ + b) + 2 * (x ^ 3 + a * x + b) := by
      linear_combination (l * (x₁ - x) + (y₁ - y)) * hl + (l' * (x₁ - x) + (y₁ + y)) * hl' + 2 * e₁ + 2 * e
    refine ⟨_, β * (x₁ - x), _, β * (x₁ - x), XIs.of_aff h₁ rfl,
      by rw [sub_eq_add_neg]; exact XIs.of_aff h₂ rfl, ?_, ?_, ?_⟩ <;> simp only [sd₀, sd₁, sd₂]
    · ring
    · linear_combination -β ^ 2 * hs
    · linear_combination -β ^ 2 * (l * l' * (x₁ - x) + (x₁ ^ 2 + x₁ * x + x ^ 2 + a)) * hm
        + β ^ 2 * (x₁ + x) * hs

theorem XIs.step {P Q : Pt a b} {x y α β α₁ β₁ α₂ β₂ : F} (hP : IsAff P x y) (h : XIs Q α β)
    (h₂ : XIs (Q - P) α₂ β₂) (hr : Roots a b x α β α₁ β₁ α₂ β₂)
    (n₂ : IsCoprime α₂ β₂) : XIs (Q + P) α₁ β₁ := by
  obtain ⟨γ, δ, γ', δ', k₁, k₂, e₀, e₁, e₂⟩ := h.roots hP
  obtain ⟨f₀, f₁, f₂⟩ := hr
  obtain ⟨p, q, e⟩ := n₂
  have c := h₂.cross k₂
  rw [f₀] at e₀
  rw [f₁] at e₁
  rw [f₂] at e₂
  have hγ : γ' = (p * γ' + q * δ') * α₂ := by linear_combination -γ' * e - q * c
  have hδ : δ' = (p * γ' + q * δ') * β₂ := by linear_combination -δ' * e + p * c
  generalize p * γ' + q * δ' = t at hγ hδ
  subst hγ hδ
  have ha : α₁ = t * γ := by
    linear_combination (-(α₁ - t * γ) * (p * α₂ + q * β₂ + 1)) * e + (p ^ 2 * α₂ + 2 * p * q * β₂) * e₂
      + q ^ 2 * β₂ * e₁ - q ^ 2 * α₂ * e₀
  have hb : β₁ = t * δ := by
    linear_combination (-(β₁ - t * δ) * (p * α₂ + q * β₂ + 1)) * e + (q ^ 2 * β₂ + 2 * p * q * α₂) * e₀
      + p ^ 2 * α₂ * e₁ - p ^ 2 * β₂ * e₂
  exact ⟨fun h0 => by rw [hb, k₁.1 h0, mul_zero], fun x' y' h' => by rw [ha, hb, k₁.2 x' y' h']; ring⟩

end Points

/-! ## `x(m P)` in lowest terms -/

variable {K : Type*} [Field K] {a b : K}

theorem Roots.isCoprime (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {A B A₁ B₁ A₂ B₂ : K[X]}
    (h : Roots (C a) (C b) X A B A₁ B₁ A₂ B₂) (hc : IsCoprime A B) : IsCoprime A₁ B₁ := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine isCoprime_of_prime_dvd ?_ fun π hπ hA hB => ?_
  · rintro ⟨rfl, rfl⟩
    have e : A = X * B := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₀.trans (zero_mul _)))
    have hB : IsUnit B := hc.isUnit_of_dvd' ⟨X, by rw [e, mul_comm]⟩ dvd_rfl
    have := (natDegree_xPoly (a := a) (b := b) h2 1).2.2
    refine this (mul_left_cancel₀ (pow_ne_zero 2 hB.ne_zero) ?_)
    simp only [sd₁, e, xIter, xDen] at h₁ ⊢
    linear_combination h₁
  · have d₀ : π ∣ A - X * B := hπ.dvd_of_dvd_pow (h₀ ▸ hB.mul_right B₂ : π ∣ sd₀ X A B)
    have d₁ : π ∣ sd₁ (C a) (C b) X A B := h₁ ▸ (hA.mul_right _).add (hB.mul_left _)
    have d₂ : π ∣ sd₂ (C a) (C b) X A B := h₂ ▸ hA.mul_right _
    obtain ⟨c, e⟩ := d₀
    obtain rfl : A = X * B + π * c := by linear_combination e
    have nB : ¬π ∣ B ^ 2 := fun h => by
      have := hπ.dvd_of_dvd_pow h
      exact hπ.not_isUnit (hc.isUnit_of_dvd' ((this.mul_left _).add (dvd_mul_right _ _)) this)
    have k₁ : π ∣ B ^ 2 * (xPoly a b 1).2 := by
      convert d₁.sub (dvd_mul_right π (2 * c * (3 * X ^ 2 * B + C a * B + X * π * c))) using 1
      simp only [sd₁, xIter, xDen]; ring
    have k₂ : π ∣ B ^ 2 * (xPoly a b 1).1 := by
      convert d₂.sub (dvd_mul_right π
        (c * (2 * X * (X ^ 2 - C a) * B + X ^ 2 * π * c - 4 * C b * B))) using 1
      simp only [sd₂, xIter, xNum]; ring
    exact hπ.not_isUnit ((isCoprime_xPoly h2 hD 1).isUnit_of_dvd'
      ((hπ.dvd_or_dvd k₂).resolve_left nB) ((hπ.dvd_or_dvd k₁).resolve_left nB))

theorem natDegree_sd {A B : K[X]} (h : B.natDegree < A.natDegree) :
    (sd₁ (C a) (C b) X A B).natDegree ≤ 2 * A.natDegree + 1 ∧
      (sd₂ (C a) (C b) X A B).natDegree = 2 * A.natDegree + 2 := by
  have hA : A ≠ 0 := by rintro rfl; simp at h
  have hXA : (X * A).natDegree = A.natDegree + 1 := natDegree_X_mul hA
  have hXB : (X * B).natDegree ≤ A.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have haB : (C a * B).natDegree ≤ B.natDegree := natDegree_C_mul_le _ _
  have hs : (A + X * B).natDegree ≤ A.natDegree := (natDegree_add_le _ _).trans (max_le le_rfl hXB)
  constructor
  · have e : sd₁ (C a) (C b) X A B = C 2 * ((A + X * B) * (X * A + C a * B)) + C (4 * b) * B ^ 2 := by
      simp only [sd₁, map_mul, map_ofNat]; ring
    have h₁ : (X * A + C a * B).natDegree ≤ A.natDegree + 1 :=
      (natDegree_add_le _ _).trans (max_le hXA.le (by omega))
    rw [e]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by omega))) ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le.trans (by omega))))
  · have e : sd₂ (C a) (C b) X A B = (X * A - C a * B) ^ 2 - C (4 * b) * (B * (A + X * B)) := by
      simp only [sd₂, map_mul, map_ofNat]; ring
    have h₁ : (X * A - C a * B).natDegree = A.natDegree + 1 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hXA]
    rw [e, natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow, h₁, mul_add]
    rw [natDegree_pow, h₁]
    exact ((natDegree_C_mul_le _ _).trans natDegree_mul_le).trans_lt (by omega)

universe v

/-- At every finite point `P = (x, y)` of the curve over any field over `K` (in the universe `v`),
`(A(x) : B(x))` is `x(m P)`. -/
def XMulAt (a b : K) (m : ℕ) (A B : K[X]) : Prop :=
  ∀ (F : Type v) [Field F] [DecidableEq F] (φ : K[X] →+* F) (P : Pt (φ (C a)) (φ (C b))) (y : F),
    IsAff P (φ X) y → XIs (m • P) (φ A) (φ B)

theorem exists_xMul_pair (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (m : ℕ) :
    ∃ A B A' B' : K[X], IsCoprime A B ∧ IsCoprime A' B' ∧ A.natDegree = (m + 1) ^ 2 ∧
      A'.natDegree = m ^ 2 ∧ B.natDegree < A.natDegree ∧ (B'.natDegree < A'.natDegree ∨ B' = 0) ∧
      IsRoot' (C a) (C b) X A B A' B' ∧ XMulAt.{v} a b (m + 1) A B ∧ XMulAt.{v} a b m A' B' := by
  induction m with
  | zero =>
    refine ⟨X, 1, 1, 0, isCoprime_one_right, isCoprime_one_left, by simp, by simp, by simp, .inr rfl,
      by simp [IsRoot', sd₀], fun F _ _ φ P y h => ?_, fun F _ _ φ P y h => ?_⟩
    · simpa using XIs.of_aff h (mul_one _).symm
    · simpa using XIs.zero 1
  | succ m ih =>
    obtain ⟨A, B, A', B', c, c', d, d', l, l', r, s, s'⟩ := ih
    obtain ⟨A₁, B₁, hr⟩ := r.exists_roots c'
    obtain ⟨d₁, d₂⟩ := natDegree_sd (a := a) (b := b) l
    have n₂ : A₁ * A' ≠ 0 := fun h0 => by
      rw [hr.2.2, h0, natDegree_zero] at d₂
      omega
    rw [hr.2.2, natDegree_mul (left_ne_zero_of_mul n₂) (right_ne_zero_of_mul n₂)] at d₂
    have dA : A₁.natDegree = (m + 1 + 1) ^ 2 := by nlinarith
    refine ⟨A₁, B₁, A, B, hr.isCoprime h2 hD c, c, dA, d, ?_, .inl l, hr.isRoot,
      fun F _ _ φ P y h => ?_, s⟩
    · by_cases hB : B₁ = 0
      · rw [hB, natDegree_zero, dA]; positivity
      have e : A' * B₁ = sd₁ (C a) (C b) X A B - A₁ * B' := by rw [hr.2.1]; ring
      have h₁ : (A₁ * B').natDegree ≤ 2 * A.natDegree + 1 := by
        rcases l' with l' | rfl
        · exact natDegree_mul_le.trans (by omega)
        · simp
      have h₃ := (natDegree_sub_le (sd₁ (C a) (C b) X A B) (A₁ * B')).trans (max_le d₁ h₁)
      rw [← e, natDegree_mul (right_ne_zero_of_mul n₂) hB] at h₃
      omega
    · rw [succ_nsmul]
      refine XIs.step h (s F φ P y h) ?_ (hr.map φ) (c'.map φ)
      rw [succ_nsmul, add_sub_cancel_right]
      exact s' F φ P y h

/-- STATUS: On an elliptic curve in characteristic not 2, for every `m ≥ 1` there are coprime polynomials `A, B` with
`deg A = m²` and `deg B < m²` such that `x(m P) = A(x) / B(x)` at every point `P = (x, y)` over every extension
field, and `B(x) = 0` where `m P = O`. -/
theorem exists_xMul (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ A B : K[X], IsCoprime A B ∧ A.natDegree = m ^ 2 ∧ B.natDegree < m ^ 2 ∧
      XMulAt.{v} a b m A B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨A, B, -, -, c, -, d, -, l, -, -, s, -⟩ := exists_xMul_pair.{v} h2 hD m
  exact ⟨A, B, c, d, d ▸ l, s⟩

/-! ## The bound -/

theorem two_mul_natDegree_le_pole {A B : K[X]} (hc : IsCoprime A B) {u v : Fn a b} (hv : v ≠ 0)
    (h : u * ofX a b B = v * ofX a b A) : 2 * A.natDegree ≤ pole u := by
  by_cases hA : A = 0
  · simp [hA]
  have e := congrArg (Algebra.norm K[X]) h
  rw [map_mul, map_mul, norm_ofX, norm_ofX] at e
  have hu : Algebra.norm K[X] u ≠ 0 := fun h0 =>
    mul_ne_zero (norm_ne_zero hv) (pow_ne_zero 2 hA) (by rw [← e, h0, zero_mul])
  have hd : A ^ 2 ∣ Algebra.norm K[X] u := hc.pow.dvd_of_dvd_mul_right ⟨_, e.trans (mul_comm _ _)⟩
  simpa [pole] using natDegree_le_of_dvd hd hu

theorem pow_le_depth (V : Submodule K (Fn a b)) (t : ℕ) : V ^ (2 ^ t) ≤ Depth V t := by
  induction t with
  | zero => simp [Depth]
  | succ t ih =>
    rw [pow_succ, mul_two, pow_add]
    exact (mul_le_mul' ih ih).trans le_sup_right

/-- By the equation of the curve `x³` has degree two in `1, x, y`. -/
theorem x_pow_mem (d : ℕ) : ∀ i, 2 * i ≤ 3 * d → fnX a b ^ i ∈ affineInputs a b ^ d := by
  have h1 : (1 : Fn a b) ∈ affineInputs a b := Submodule.subset_span (by simp)
  have hx : fnX a b ∈ affineInputs a b := Submodule.subset_span (by simp)
  have hy : fnY a b ∈ affineInputs a b := Submodule.subset_span (by simp)
  have two : ∀ i ≤ 3, fnX a b ^ i ∈ affineInputs a b ^ 2 := fun i hi => by
    rw [pow_two]
    interval_cases i
    · simpa using Submodule.mul_mem_mul h1 h1
    · simpa using Submodule.mul_mem_mul h1 hx
    · simpa [pow_two] using Submodule.mul_mem_mul hx hx
    · convert sub_mem (sub_mem (Submodule.mul_mem_mul hy hy)
        (Submodule.smul_mem _ a (Submodule.mul_mem_mul h1 hx)))
        (Submodule.smul_mem _ b (Submodule.mul_mem_mul h1 h1)) using 1
      rw [← pow_two, fnY_sq]
      simp only [smul_eq_ofX_mul, fnX, map_add, map_mul, map_pow]; ring
  induction d using Nat.twoStepInduction with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  | one =>
    intro i hi
    have : i ≤ 1 := by omega
    interval_cases i <;> simpa
  | more d ih _ =>
    intro i hi
    rw [pow_add]
    by_cases h : 3 ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [pow_add]
      exact Submodule.mul_mem_mul (ih j (by omega)) (two 3 le_rfl)
    · simpa using Submodule.mul_mem_mul (ih 0 (by omega)) (two i (by omega))

theorem ofX_mem_depth {p : K[X]} {t : ℕ} (h : 2 * p.natDegree ≤ 3 * 2 ^ t) :
    ofX a b p ∈ Depth (affineInputs a b) t := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_pow, ← smul_eq_ofX_mul]
  exact Submodule.smul_mem _ _ (pow_le_depth _ t (x_pow_mem _ i (by omega)))

/-- The field of rational functions on the curve. -/
abbrev RatFn (a b : K) := FractionRing (Fn a b)

/-- A function without poles at finite points as a rational function. -/
noncomputable abbrev toRat (a b : K) : Fn a b →+* RatFn a b := algebraMap _ _

/-- The points of the curve over its own function field. -/
abbrev GenericPt (a b : K) := Pt (toRat a b (ofX a b (C a))) (toRat a b (ofX a b (C b)))

/-- `u / v` is the function `x(m P)`: for the generic point `G`, whose coordinates are the functions `x` and `y`,
the point `m G` is finite with the x-coordinate `u / v`. -/
def IsXMulBy [DecidableEq (RatFn a b)] (m : ℕ) (u v : Fn a b) : Prop :=
  v ≠ 0 ∧ ∃ (G : GenericPt a b) (ξ η : RatFn a b), IsAff G (toRat a b (fnX a b)) (toRat a b (fnY a b)) ∧
    IsAff (m • G) ξ η ∧ toRat a b u = ξ * toRat a b v

section
variable (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {m t : ℕ} (hm : 1 ≤ m) {u v : Fn a b}
include h2 hD hm

section
variable [DecidableEq (RatFn a b)]

/-- STATUS: On an elliptic curve in characteristic not 2, if `u / v = x(m P)`, `m ≥ 1`, for functions `u, v` without
poles at finite points, then `u` has a pole of order at least `2 m²` at infinity. -/
theorem IsXMulBy.pole (h : IsXMulBy m u v) : 2 * m ^ 2 ≤ pole u := by
  obtain ⟨A, B, c, d, -, s⟩ := exists_xMul h2 hD hm
  obtain ⟨hv, G, ξ, η, hG, hmG, e⟩ := h
  have e' := (s (RatFn a b) ((toRat a b).comp (ofX a b)) G _ hG).2 ξ η hmG
  rw [← d]
  refine two_mul_natDegree_le_pole c hv (IsFractionRing.injective _ (RatFn a b) ?_)
  simp only [RingHom.comp_apply] at e'
  rw [map_mul, map_mul, e, e']; ring

/-- STATUS: On an elliptic curve in characteristic not 2, for `m ≥ 1`: from inputs with poles of order at most `d` at
infinity, a numerator of `x(m P)`, over any denominator, of
multiplicative depth `t` has `2 m² ≤ d · 2ᵗ`. -/
theorem two_mul_sq_le_of_depth_of_pole {V₀ : Submodule K (Fn a b)} {d : ℕ} (h₀ : ∀ f ∈ V₀, pole f ≤ d)
    (hu : u ∈ Depth V₀ t) (h : IsXMulBy m u v) : 2 * m ^ 2 ≤ d * 2 ^ t :=
  (h.pole h2 hD hm).trans (pole_le_of_depth h₀ hu)

/-- STATUS: On an elliptic curve in characteristic not 2: from `x, y` a numerator `u` of `x(m P) = u / v` of
multiplicative depth `t` has `2 m² ≤ 3 · 2ᵗ`, for every `m ≥ 1` and whatever the denominator `v` is. -/
theorem two_mul_sq_le_of_depth (hu : u ∈ Depth (affineInputs a b) t) (h : IsXMulBy m u v) :
    2 * m ^ 2 ≤ 3 * 2 ^ t :=
  two_mul_sq_le_of_depth_of_pole h2 hD hm pole_affineInputs hu h

/-- STATUS: On an elliptic curve in characteristic not 2 the condition `IsXMulBy` can be met for every `m ≥ 1`: the
generic point exists, its multiple by `m` is finite, and `x(m P) = u / v` with a numerator whose pole has order exactly `2 m²`. -/
theorem exists_isXMulBy : ∃ u v : Fn a b, IsXMulBy m u v ∧ pole u = 2 * m ^ 2 := by
  obtain ⟨A, B, c, d, -, s⟩ := exists_xMul h2 hD hm
  have hB : B ≠ 0 := by
    rintro rfl
    have := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 c)
    have : 0 < m ^ 2 := by positivity
    omega
  have inj : Function.Injective ((toRat a b).comp (ofX a b)) :=
    (IsFractionRing.injective (Fn a b) (RatFn a b)).comp (FaithfulSMul.algebraMap_injective K[X] (Fn a b))
  have hy : toRat a b (fnY a b) ^ 2 = (toRat a b).comp (ofX a b) (X ^ 3 + C a * X + C b) := by
    rw [← map_pow, fnY_sq]; rfl
  have hns : (short (toRat a b (ofX a b (C a))) (toRat a b (ofX a b (C b)))).Nonsingular
      (toRat a b (fnX a b)) (toRat a b (fnY a b)) := by
    rw [nonsingular_iff', short_equation_iff]
    refine ⟨by simpa [fnX] using hy, .inr fun h0 => ?_⟩
    refine (natDegree_xPoly (a := a) (b := b) h2 1).2.2 (inj ?_)
    simp only [short, zero_mul, add_zero] at h0
    have e : (xPoly a b 1).2 = 4 * (X ^ 3 + C a * X + C b) := by simp only [xIter, xDen]; ring
    rw [e, map_mul, ← hy, map_zero, map_ofNat]
    linear_combination (2 * toRat a b (fnY a b)) * h0
  have hG : IsAff (.some _ _ hns : GenericPt a b) _ _ := ⟨hns, rfl⟩
  have k := s (RatFn a b) ((toRat a b).comp (ofX a b)) _ _ hG
  obtain ⟨ξ, η, h⟩ := exists_isAff fun h0 => hB (inj ((k.1 h0).trans (map_zero _).symm))
  refine ⟨ofX a b A, ofX a b B, ⟨fun h0 => hB (inj ?_), _, ξ, η, hG, h, k.2 ξ η h⟩, by rw [pole_ofX, d]⟩
  rw [RingHom.comp_apply, h0, map_zero, map_zero]

/-- STATUS: On an elliptic curve in characteristic not 2, for every `m ≥ 1`: `x(m P) = u / v` with `u` and `v` of
multiplicative depth at most `t` in `x, y` is possible exactly if `2 m² ≤ 3 · 2ᵗ`. -/
theorem exists_depth_iff : (∃ u ∈ Depth (affineInputs a b) t, ∃ v ∈ Depth (affineInputs a b) t, IsXMulBy m u v) ↔
    2 * m ^ 2 ≤ 3 * 2 ^ t := by
  refine ⟨fun ⟨_, hu, _, _, h⟩ => two_mul_sq_le_of_depth h2 hD hm hu h, fun ht => ?_⟩
  obtain ⟨A, B, c, d, dB, s⟩ := exists_xMul h2 hD hm
  obtain ⟨u, v, ⟨hv, G, ξ, η, hG, hmG, e⟩, -⟩ := exists_isXMulBy h2 hD hm
  have k := (s (RatFn a b) ((toRat a b).comp (ofX a b)) G _ hG).2 ξ η hmG
  have hB : B ≠ 0 := by
    rintro rfl
    have := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 c)
    have : 0 < m ^ 2 := by positivity
    omega
  exact ⟨_, ofX_mem_depth (p := A) (by omega), _, ofX_mem_depth (p := B) (by omega),
    fun h0 => hB (FaithfulSMul.algebraMap_injective K[X] (Fn a b) (h0.trans (map_zero _).symm)),
    G, ξ, η, hG, hmG, k⟩

end

/-- STATUS: Let `u` and `v ≠ 0` be functions of multiplicative depth at most `t` in `x, y` on an elliptic curve in
characteristic not 2, and `e, m ≥ 1`. If `u(P) = x(m P) v(P)ᵉ` at points `P` with `2 (e + 1) m²` different
`x`-coordinates, then `2 m² ≤ 3 · 2ᵗ`. -/
theorem two_mul_sq_le_of_points [DecidableEq K] {e : ℕ} (he : 1 ≤ e)
    (hu : u ∈ Depth (affineInputs a b) t) (hv : v ∈ Depth (affineInputs a b) t) (hv0 : v ≠ 0)
    (S : Finset K) (hS : 2 * (e + 1) * m ^ 2 ≤ S.card)
    (h : ∀ x ∈ S, ∃ (y : K) (P : Pt a b) (hP : IsAff P x y) (x' y' : K), IsAff (m • P) x' y' ∧
      valueAt hP u = x' * valueAt hP v ^ e) : 2 * m ^ 2 ≤ 3 * 2 ^ t := by
  obtain ⟨A, B, c, dA, dB, s⟩ := exists_xMul h2 hD hm
  have du := pole_le_of_depth pole_affineInputs hu
  have dv := pole_le_of_depth pole_affineInputs hv
  by_contra hlt
  refine hlt (le_trans ?_ du)
  rw [← dA]
  refine two_mul_natDegree_le_pole c (pow_ne_zero e hv0) (sub_eq_zero.1 ?_)
  refine eq_zero_of_zeros S (lt_of_lt_of_le ?_ hS) fun x hx => ?_
  · refine (pole_sub_le _ _).trans_lt (max_lt ((pole_mul_le _ _).trans_lt ?_)
      ((pole_mul_le _ _).trans_lt ?_))
    · rw [pole_ofX]
      nlinarith
    · rw [pole_ofX, pole_pow, dA]
      have : e * pole v < e * (2 * m ^ 2) := Nat.mul_lt_mul_of_pos_left (by omega) he
      nlinarith
  · obtain ⟨y, P, hP, x', y', hP', e⟩ := h x hx
    refine ⟨y, P, hP, ?_⟩
    have k : ∀ (a' b' : K) (_ : a' = a) (_ : b' = b),
        (∀ (P : Pt a' b') (y : K), IsAff P x y → XIs (m • P) (A.eval x) (B.eval x)) →
        A.eval x = x' * B.eval x := by
      rintro _ _ rfl rfl hs
      exact (hs P y hP).2 x' y' hP'
    have e' := k _ _ eval_C eval_C fun P y hP =>
      s K (evalRingHom x) P y ((eval_X (x := x)).symm ▸ hP : IsAff P (eval x X) y)
    rw [map_sub, map_mul, map_mul, map_pow, valueAt_ofX, valueAt_ofX, e, e']
    ring

end

/-- For `m = 2ᵏ` this gives `t ≥ 2 k`, as `two_mul_le_depth` does for the explicit fraction. -/
example (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [DecidableEq (RatFn a b)] {k t : ℕ} {u v : Fn a b}
    (hu : u ∈ Depth (affineInputs a b) t) (h : IsXMulBy (2 ^ k) u v) : 2 * k ≤ t := by
  have := two_mul_sq_le_of_depth h2 hD Nat.one_le_two_pow hu h
  rw [← pow_mul, mul_comm k, pow_mul] at this
  exact two_mul_le_of_pow (j := 0) (by norm_num) this

/-- `x(31 P)` needs ten levels: `3 · 2⁹ < 2 · 31²`. -/
example (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [DecidableEq (RatFn a b)] {t : ℕ} {u v : Fn a b}
    (hu : u ∈ Depth (affineInputs a b) t) (h : IsXMulBy 31 u v) : 10 ≤ t := by
  have := two_mul_sq_le_of_depth h2 hD (by norm_num) hu h
  by_contra hlt
  have : 2 ^ t ≤ 2 ^ 9 := Nat.pow_le_pow_right two_pos (by omega)
  omega

end NistP.LowerBound
