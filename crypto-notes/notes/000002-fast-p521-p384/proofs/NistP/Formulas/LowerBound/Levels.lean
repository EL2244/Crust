import NistP.Spec.Short
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Two levels of multiplications a doubling are the least

With enough lanes all products of a level are formed at once, and the time of a formula is its
multiplicative depth. A value has depth `0` if it is a linear combination of `1` and the inputs, and
depth `t + 1` if it is a linear combination of values of depth `t` and of products of two such
values; the constants are arbitrary and may depend on the curve. The values are functions on one
fixed curve `y² = x³ + a x + b`, elements of its coordinate ring, so the equation of the curve may
be used freely.

**The result.** A numerator of `x(2ᵏ P)`, over any denominator that needs no division, has depth at
least `2 k` in the inputs `x, y`; and `2 k` levels are enough.

**The proof.** The order of the pole at infinity (the degree of the norm to `K[x]`) is at most
`3` for the inputs and at most doubles with a level. On the other hand `x(2ᵏ P) = Aₖ(x) / Bₖ(x)`
in lowest terms with `deg Aₖ = 4ᵏ`, so `Aₖ²` divides the norm of any numerator: `2 · 4ᵏ ≤ 3 · 2ᵗ`.

**What is not covered.** Division; states with a free denominator or with quotients such as the
affine slope (all inputs are polynomials in `x, y`; for quotients see `NistP.Formulas.LowerBound.Quotients`); multipliers other than `2ᵏ` (see
`NistP.Formulas.LowerBound.Multiplier`); tables of a fixed base; branches; and, over a finite field, runs so long
that `4ᵏ` comes near the number of points, where an identity at all points need not be an identity of
functions. The number of multiplications a level is not bounded.
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

/-! ## Depth -/
section Depth
variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- The values of multiplicative depth at most `t` over the inputs `V₀`. -/
def Depth (V₀ : Submodule K R) : ℕ → Submodule K R
  | 0 => V₀
  | t + 1 => Depth V₀ t ⊔ Depth V₀ t * Depth V₀ t

variable {V₀ : Submodule K R} {t : ℕ}

theorem Depth.mono {s : ℕ} (h : s ≤ t) : Depth V₀ s ≤ Depth V₀ t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

theorem Depth.mul_mem {f g : R} (hf : f ∈ Depth V₀ t) (hg : g ∈ Depth V₀ t) :
    f * g ∈ Depth V₀ (t + 1) :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul hf hg)

/-- A product of four values takes two levels. -/
theorem Depth.mul_mem₄ {f g f' g' : R} (hf : f ∈ Depth V₀ t) (hg : g ∈ Depth V₀ t)
    (hf' : f' ∈ Depth V₀ t) (hg' : g' ∈ Depth V₀ t) : f * g * (f' * g') ∈ Depth V₀ (t + 2) :=
  Depth.mul_mem (Depth.mul_mem hf hg) (Depth.mul_mem hf' hg')

/-- A level at most doubles a degree. -/
theorem Depth.bound (δ : R → ℕ) (hadd : ∀ f g, δ (f + g) ≤ max (δ f) (δ g))
    (hmul : ∀ f g, δ (f * g) ≤ δ f + δ g) {d : ℕ} (h₀ : ∀ f ∈ V₀, δ f ≤ d) :
    ∀ f ∈ Depth V₀ t, δ f ≤ d * 2 ^ t := by
  induction t with
  | zero => simpa [Depth] using h₀
  | succ t ih =>
    intro f hf
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
    rw [pow_succ, ← mul_assoc]
    refine (hadd _ _).trans (max_le ((ih v hv).trans (by omega)) ?_)
    refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) fun f g hf hg => ?_
    · have := hmul f g
      have := ih f hf
      have := ih g hg
      omega
    · exact (hadd f g).trans (max_le hf hg)

end Depth

/-! ## The `x`-coordinate of `2ᵏ P` -/
section Iterate
variable {R : Type*} [CommRing R]

/-- The numerator of `x(2 P)` for `x(P) = X / Z`. -/
def xNum (a b X Z : R) : R := X ^ 4 - 2 * a * X ^ 2 * Z ^ 2 - 8 * b * X * Z ^ 3 + a ^ 2 * Z ^ 4
/-- The denominator of `x(2 P)` for `x(P) = X / Z`. -/
def xDen (a b X Z : R) : R := 4 * Z * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)

/-- Numerator and denominator of `x(2ᵏ P)` for `x(P) = x`. -/
def xIter (a b x : R) : ℕ → R × R
  | 0 => (x, 1)
  | k + 1 => (xNum a b (xIter a b x k).1 (xIter a b x k).2,
      xDen a b (xIter a b x k).1 (xIter a b x k).2)

theorem map_xIter {S : Type*} [CommRing S] (φ : R →+* S) (a b x : R) (k : ℕ) :
    φ (xIter a b x k).1 = (xIter (φ a) (φ b) (φ x) k).1 ∧
      φ (xIter a b x k).2 = (xIter (φ a) (φ b) (φ x) k).2 := by
  induction k with
  | zero => simp [xIter]
  | succ k ih => simp [xIter, xNum, xDen, map_ofNat, ih.1, ih.2]

/-- The doubling map keeps a fraction in lowest terms, by the two Bézout identities of
Silverman, *The Arithmetic of Elliptic Curves*, VIII.4.3. -/
theorem isCoprime_xNum_xDen {a b X Z : R} (hD : IsUnit (4 * (4 * a ^ 3 + 27 * b ^ 2)))
    (h : IsCoprime X Z) : IsCoprime (xNum a b X Z) (xDen a b X Z) := by
  obtain ⟨c, hc⟩ := hD.exists_left_inv
  obtain ⟨p, q, e⟩ := h.pow (m := 7) (n := 7)
  refine ⟨c * (p * (4 * (4 * a ^ 3 + 27 * b ^ 2) * X ^ 3 - 4 * a ^ 2 * b * X ^ 2 * Z
        + 4 * a * (3 * a ^ 3 + 22 * b ^ 2) * X * Z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * Z ^ 3)
      + q * (12 * X ^ 2 * Z + 16 * a * Z ^ 3)),
    c * (p * (a ^ 2 * b * X ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * X ^ 2 * Z
        + 2 * b * (13 * a ^ 3 + 96 * b ^ 2) * X * Z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * Z ^ 3)
      - q * (3 * X ^ 3 - 5 * a * X * Z ^ 2 - 27 * b * Z ^ 3)), ?_⟩
  rw [xNum, xDen]
  linear_combination (c * (4 * (4 * a ^ 3 + 27 * b ^ 2))) * e + hc

theorem isCoprime_xIter {a b : R} (hD : IsUnit (4 * (4 * a ^ 3 + 27 * b ^ 2))) (x : R) (k : ℕ) :
    IsCoprime (xIter a b x k).1 (xIter a b x k).2 := by
  induction k with
  | zero => exact isCoprime_one_right
  | succ k ih => exact isCoprime_xNum_xDen hD ih

end Iterate

variable {K : Type*} [Field K] {a b : K}

/-- STATUS: If `P = (x, y)` and `2ᵏ P = (x', y')` are finite points, then `x' Bₖ(x) = Aₖ(x)` for the
pair `(Aₖ, Bₖ) = xIter a b x k`. -/
theorem xIter_spec [DecidableEq K] {P : Pt a b} {x y : K} (h : IsAff P x y) (k : ℕ) {x' y' : K}
    (h' : IsAff (2 ^ k • P) x' y') : x' * (xIter a b x k).2 = (xIter a b x k).1 := by
  induction k generalizing x' y' with
  | zero =>
    rw [pow_zero, one_smul] at h'
    simp [xIter, (h.unique h').1]
  | succ k ih =>
    rw [pow_succ', mul_smul, two_smul] at h'
    obtain ⟨x₁, y₁, h₁⟩ := exists_isAff (P := 2 ^ k • P) fun h0 => h'.ne_zero (by simp [h0])
    have hy : 2 * y₁ ≠ 0 := fun h0 => h'.ne_zero (h₁.add_self_eq_zero_iff.2 h0)
    have hl := div_mul_cancel₀ (3 * x₁ ^ 2 + a) hy
    have e := (h'.unique (h₁.double hy hl)).1
    have he := h₁.eqn
    generalize (3 * x₁ ^ 2 + a) / (2 * y₁) = s at hl e
    simp only [xIter, xNum, xDen, ← ih h₁, e]
    linear_combination (xIter a b x k).2 ^ 4 * ((s * (2 * y₁) + 3 * x₁ ^ 2 + a) * hl
      - 4 * s ^ 2 * he)

/-- `Aₖ` and `Bₖ` as polynomials in `x`. -/
noncomputable abbrev xPoly (a b : K) (k : ℕ) : K[X] × K[X] := xIter (C a) (C b) X k

theorem natDegree_xPoly (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (xPoly a b k).1.natDegree = 4 ^ k ∧ (xPoly a b k).2.natDegree + 1 = 4 ^ k ∧
      (xPoly a b k).2 ≠ 0 := by
  induction k with
  | zero => simp [xIter]
  | succ k ih =>
    obtain ⟨hA, hB, hB0⟩ := ih
    simp only [xPoly, xIter, pow_succ 4 k] at hA hB hB0 ⊢
    generalize (xIter (C a) (C b) X k).1 = p at *
    generalize (xIter (C a) (C b) X k).2 = q at *
    have term : ∀ (c : K) (i j : ℕ), (C c * p ^ i * q ^ j).natDegree
        ≤ i * p.natDegree + j * q.natDegree := fun c i j =>
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_pow_le)
        natDegree_pow_le)
    have e₁ : xNum (C a) (C b) p q = p ^ 4 + (C (-2 * a) * p ^ 2 * q ^ 2
        + (C (-8 * b) * p ^ 1 * q ^ 3 + C (a ^ 2) * p ^ 0 * q ^ 4)) := by
      simp only [xNum, map_mul, map_neg, map_pow, map_ofNat]; ring
    have e₂ : xDen (C a) (C b) p q
        = C (2 * 2) * (q * (p ^ 3 + (C a * p ^ 1 * q ^ 2 + C b * p ^ 0 * q ^ 3))) := by
      simp only [xDen, map_mul, map_ofNat]; ring
    have d₃ : (p ^ 3 + (C a * p ^ 1 * q ^ 2 + C b * p ^ 0 * q ^ 3)).natDegree = 3 * 4 ^ k := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, hA]
      rw [natDegree_pow]
      exact (natDegree_add_le _ _).trans_lt
        (max_lt ((term _ _ _).trans_lt (by omega)) ((term _ _ _).trans_lt (by omega)))
    have n₃ : p ^ 3 + (C a * p ^ 1 * q ^ 2 + C b * p ^ 0 * q ^ 3) ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at d₃
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [e₁, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, hA, mul_comm]
      rw [natDegree_pow]
      refine (natDegree_add_le _ _).trans_lt (max_lt ((term _ _ _).trans_lt (by omega)) ?_)
      exact (natDegree_add_le _ _).trans_lt
        (max_lt ((term _ _ _).trans_lt (by omega)) ((term _ _ _).trans_lt (by omega)))
    · rw [e₂, natDegree_C_mul (mul_ne_zero h2 h2), natDegree_mul hB0 n₃, d₃]
      omega
    · rw [e₂]
      exact mul_ne_zero (C_ne_zero.2 (mul_ne_zero h2 h2)) (mul_ne_zero hB0 n₃)

theorem isCoprime_xPoly (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) :
    IsCoprime (xPoly a b k).1 (xPoly a b k).2 := by
  refine isCoprime_xIter ?_ _ _
  have := isUnit_C.2 (mul_ne_zero (mul_ne_zero h2 h2) hD).isUnit
  convert this using 1
  simp only [map_mul, map_add, map_pow, map_ofNat]; ring

/-! ## Functions on the curve and the order of their pole at infinity -/

/-- The functions `K[x, y] / (y² - x³ - a x - b)`. -/
abbrev Fn (a b : K) := (short a b).CoordinateRing

/-- A polynomial in `x` as a function on the curve. -/
noncomputable def ofX (a b : K) : K[X] →+* Fn a b := algebraMap K[X] (Fn a b)

/-- The function `x`. -/
noncomputable def fnX (a b : K) : Fn a b := ofX a b X
/-- The function `y`. -/
noncomputable def fnY (a b : K) : Fn a b := CoordinateRing.mk (short a b) Y

/-- What is free: linear combinations of `1, x, y`. -/
noncomputable def affineInputs (a b : K) : Submodule K (Fn a b) :=
  Submodule.span K {1, fnX a b, fnY a b}

/-- The order of the pole at infinity: the degree of the norm to `K[x]`. -/
noncomputable def pole (f : Fn a b) : ℕ := (Algebra.norm K[X] f).natDegree

theorem norm_ofX (p : K[X]) : Algebra.norm K[X] (ofX a b p) = p ^ 2 := by
  exact (Algebra.norm_algebraMap_of_basis (CoordinateRing.basis (short a b)) p).trans (by simp)

theorem norm_ne_zero {f : Fn a b} (h : f ≠ 0) : Algebra.norm K[X] f ≠ 0 :=
  (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis (short a b))).2 h

theorem pole_ofX (p : K[X]) : pole (ofX a b p) = 2 * p.natDegree := by
  rw [pole, norm_ofX, natDegree_pow]

theorem pole_mul_le (f g : Fn a b) : pole (f * g) ≤ pole f + pole g := by
  rw [pole, map_mul]; exact natDegree_mul_le

theorem pole_pow (f : Fn a b) (e : ℕ) : pole (f ^ e) = e * pole f := by
  rw [pole, map_pow, natDegree_pow, pole]

theorem smul_eq_ofX_mul (c : K) (f : Fn a b) : c • f = ofX a b (C c) * f := by
  rw [← algebraMap_smul K[X], Algebra.smul_def, algebraMap_eq, ofX]

theorem pole_smul_le (c : K) (f : Fn a b) : pole (c • f) ≤ pole f := by
  rw [smul_eq_ofX_mul]
  simpa [pole_ofX] using pole_mul_le (ofX a b (C c)) f

theorem pole_add_le (f g : Fn a b) : pole (f + g) ≤ max (pole f) (pole g) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  obtain ⟨p', q', rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  rw [add_add_add_comm, ← add_smul, ← add_smul, pole, natDegree_le_iff_degree_le]
  refine le_trans ?_ (max_le (degree_le_of_natDegree_le (le_max_left _ _))
    (degree_le_of_natDegree_le (le_max_right _ _)))
  simp only [CoordinateRing.degree_norm_smul_basis]
  refine max_le ?_ ?_
  · rcases le_max_iff.1 (degree_add_le p p') with h | h
    · exact le_max_of_le_left (le_max_of_le_left (nsmul_le_nsmul_right h 2))
    · exact le_max_of_le_right (le_max_of_le_left (nsmul_le_nsmul_right h 2))
  · rcases le_max_iff.1 (degree_add_le q q') with h | h
    · exact le_max_of_le_left (le_max_of_le_right (by gcongr))
    · exact le_max_of_le_right (le_max_of_le_right (by gcongr))

theorem pole_sub_le (f g : Fn a b) : pole (f - g) ≤ max (pole f) (pole g) := by
  rw [sub_eq_add_neg, ← neg_one_smul K g]
  exact (pole_add_le _ _).trans (max_le_max le_rfl (pole_smul_le _ _))

theorem pole_fnX : pole (fnX a b) = 2 := by simp [fnX, pole_ofX]

theorem pole_fnY : pole (fnY a b) = 3 := by
  have := CoordinateRing.degree_norm_smul_basis (W' := short a b) 0 1
  simp only [zero_smul, one_smul, zero_add, degree_zero, degree_one] at this
  exact natDegree_eq_of_degree_eq_some this

theorem pole_affineInputs : ∀ f ∈ affineInputs a b, pole f ≤ 3 := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | rfl
    · simp [pole]
    · simp [pole_fnX]
    · simp [pole_fnY]
  | zero => rw [← map_zero (ofX a b), pole_ofX]; simp
  | add f g _ _ hf hg => exact (pole_add_le f g).trans (max_le hf hg)
  | smul c f _ hf => exact (pole_smul_le c f).trans hf

/-- STATUS: From inputs with poles of order at most `d` at infinity, a value of multiplicative depth
`t` has a pole of order at most `d · 2ᵗ`. -/
theorem pole_le_of_depth {V₀ : Submodule K (Fn a b)} {d t : ℕ} (h₀ : ∀ f ∈ V₀, pole f ≤ d)
    {f : Fn a b} (hf : f ∈ Depth V₀ t) : pole f ≤ d * 2 ^ t :=
  Depth.bound pole pole_add_le pole_mul_le h₀ f hf

/-! ## The bound -/

/-- `u / v` is the function `x(2ᵏ P)`. -/
def IsXMul (a b : K) (k : ℕ) (u v : Fn a b) : Prop :=
  v ≠ 0 ∧ u * ofX a b (xPoly a b k).2 = v * ofX a b (xPoly a b k).1

theorem two_mul_le_of_pow {d j k t : ℕ} (hd : d < 2 ^ (j + 2)) (h : 2 * 4 ^ k ≤ d * 2 ^ t) :
    2 * k ≤ t + j := by
  have : 2 ^ (2 * k + 1) < 2 ^ (j + 2 + t) := by
    rw [pow_succ', pow_mul, pow_add _ _ t]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right hd (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  omega

section
variable (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {k t : ℕ} {u v : Fn a b}
include h2 hD

/-- STATUS: On an elliptic curve in characteristic not 2, if `u / v = x(2ᵏ P)` for functions `u, v`
without poles at finite points, then `u` has a pole of order at least `2 · 4ᵏ` at infinity, and `v`
one of order two less than `u`. -/
theorem IsXMul.pole (h : IsXMul a b k u v) : 2 * 4 ^ k ≤ pole u ∧ pole u = pole v + 2 := by
  obtain ⟨dA, dB, hB⟩ := natDegree_xPoly (a := a) (b := b) h2 k
  have hA : (xPoly a b k).1 ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at dA
    exact absurd dA (by positivity : 0 < 4 ^ k).ne
  have e := congrArg (Algebra.norm K[X]) h.2
  rw [map_mul, map_mul, norm_ofX, norm_ofX] at e
  obtain ⟨m, hm⟩ : (xPoly a b k).1 ^ 2 ∣ Algebra.norm K[X] u :=
    (isCoprime_xPoly h2 hD k).pow.dvd_of_dvd_mul_right ⟨_, e.trans (mul_comm _ _)⟩
  have hm' : Algebra.norm K[X] v = (xPoly a b k).2 ^ 2 * m :=
    mul_right_cancel₀ (pow_ne_zero 2 hA) (by rw [← e, hm]; ring)
  have hm0 : m ≠ 0 := fun h0 => norm_ne_zero h.1 (by rw [hm', h0, mul_zero])
  rw [LowerBound.pole, LowerBound.pole, hm, hm', natDegree_mul (pow_ne_zero 2 hA) hm0,
    natDegree_mul (pow_ne_zero 2 hB) hm0, natDegree_pow, natDegree_pow]
  omega

/-- STATUS: From inputs with poles of order less than `2 ^ (j + 2)` at infinity, a numerator of
`x(2ᵏ P)`, over any denominator, has multiplicative depth at least `2 k - j`: from any state whose
entries are polynomials in `x, y`, a chain of consecutive doublings needs two levels of multiplications a doubling, up to a
constant. -/
theorem two_mul_le_depth_add {V₀ : Submodule K (Fn a b)} {j : ℕ}
    (h₀ : ∀ f ∈ V₀, pole f < 2 ^ (j + 2)) (hu : u ∈ Depth V₀ t) (h : IsXMul a b k u v) :
    2 * k ≤ t + j :=
  two_mul_le_of_pow (d := 2 ^ (j + 2) - 1) (Nat.sub_lt (by positivity) one_pos)
    ((h.pole h2 hD).1.trans (pole_le_of_depth (fun f hf => Nat.le_sub_one_of_lt (h₀ f hf)) hu))

/-- STATUS: From `x, y` a numerator `u` of `x(2ᵏ P) = u / v` has multiplicative depth at least
`2 k`, whatever the denominator `v` is (so also for Jacobian output, where `v` is a square). -/
theorem two_mul_le_depth (hu : u ∈ Depth (affineInputs a b) t) (h : IsXMul a b k u v) :
    2 * k ≤ t :=
  two_mul_le_depth_add h2 hD (j := 0) (fun f hf => Nat.lt_succ_of_le (pole_affineInputs f hf)) hu h

/-- STATUS: From `x, y` and `x²` (the state with the tangent's numerator `3 x² + a`) a numerator of
`x(2ᵏ P)` has multiplicative depth at least `2 k - 1`. -/
theorem two_mul_le_depth_tangent
    (hu : u ∈ Depth (affineInputs a b ⊔ Submodule.span K {fnX a b ^ 2}) t)
    (h : IsXMul a b k u v) :
    2 * k ≤ t + 1 := by
  refine two_mul_le_depth_add h2 hD (fun f hf => ?_) hu h
  obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have := pole_affineInputs g hg
  have := pole_smul_le c (fnX a b ^ 2)
  rw [pole_pow, pole_fnX] at this
  exact (pole_add_le _ _).trans_lt (max_lt (by omega) (by omega))

/-- STATUS: For `k ≥ 2` the Jacobian denominator `v` in `x(2ᵏ P) = u / v²` has multiplicative depth
at least `2 k - 1` in `x, y`. (For `k = 1` it is `2 y`, of depth `0`.) -/
theorem two_mul_le_depth_den (hk : 2 ≤ k) (hv : v ∈ Depth (affineInputs a b) t)
    (h : IsXMul a b k u (v ^ 2)) : 2 * k ≤ t + 1 := by
  obtain ⟨h₁, h₂⟩ := h.pole h2 hD
  have h₃ := pole_le_of_depth pole_affineInputs hv
  rw [pole_pow] at h₂
  by_contra hlt
  have h₄ : 2 ^ (t + 2) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right two_pos (by omega)
  have h₅ : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_mul, pow_add] at h₄
  norm_num at h₄ h₅
  omega

end

/-! ## The bound is attained -/

/-- One doubling of `x = p / q` takes two levels. -/
theorem xNum_xDen_mem_depth {V₀ : Submodule K (Fn a b)} {t : ℕ} {p q : K[X]}
    (hp : ofX a b p ∈ Depth V₀ t) (hq : ofX a b q ∈ Depth V₀ t) :
    ofX a b (xNum (C a) (C b) p q) ∈ Depth V₀ (t + 2) ∧
      ofX a b (xDen (C a) (C b) p q) ∈ Depth V₀ (t + 2) := by
  constructor
  · convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Depth.mul_mem₄ hp hp hp hp) (Submodule.smul_mem _ (-2 * a) (Depth.mul_mem₄ hp hp hq hq)))
      (Submodule.smul_mem _ (-8 * b) (Depth.mul_mem₄ hp hq hq hq)))
      (Submodule.smul_mem _ (a ^ 2) (Depth.mul_mem₄ hq hq hq hq)) using 1
    simp only [xNum, smul_eq_ofX_mul, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
  · convert Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ 4 (Depth.mul_mem₄ hp hp hp hq))
      (Submodule.smul_mem _ (4 * a) (Depth.mul_mem₄ hp hq hq hq)))
      (Submodule.smul_mem _ (4 * b) (Depth.mul_mem₄ hq hq hq hq)) using 1
    simp only [xDen, smul_eq_ofX_mul, map_add, map_mul, map_pow, map_ofNat]; ring

theorem xPoly_mem_depth (k : ℕ) : ofX a b (xPoly a b k).1 ∈ Depth (affineInputs a b) (2 * k) ∧
    ofX a b (xPoly a b k).2 ∈ Depth (affineInputs a b) (2 * k) := by
  induction k with
  | zero =>
    exact ⟨Submodule.subset_span (by simp [xIter, fnX]), Submodule.subset_span (by simp [xIter])⟩
  | succ k ih => exact xNum_xDen_mem_depth ih.1 ih.2

theorem isXMul_xPoly (h2 : (2 : K) ≠ 0) (k : ℕ) :
    IsXMul a b k (ofX a b (xPoly a b k).1) (ofX a b (xPoly a b k).2) :=
  ⟨fun h0 => (natDegree_xPoly h2 k).2.2
    (FaithfulSMul.algebraMap_injective K[X] (Fn a b) (h0.trans (map_zero _).symm)), mul_comm _ _⟩

/-- STATUS: On an elliptic curve in characteristic not 2, the least multiplicative depth at which
`x, y` give a numerator and a denominator of `x(2ᵏ P)` is exactly `2 k`. -/
theorem isLeast_depth (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) :
    IsLeast {t | ∃ u ∈ Depth (affineInputs a b) t, ∃ v ∈ Depth (affineInputs a b) t,
      IsXMul a b k u v} (2 * k) :=
  ⟨⟨_, (xPoly_mem_depth k).1, _, (xPoly_mem_depth k).2, isXMul_xPoly h2 k⟩,
    fun _ ⟨_, hu, _, _, h⟩ => two_mul_le_depth h2 hD hu h⟩

theorem fnY_sq : fnY a b ^ 2 = ofX a b (X ^ 3 + C a * X + C b) := by
  rw [fnY, ← map_pow]
  exact AdjoinRoot.mk_eq_mk (h := C (X ^ 3 + C a * X + C b)).2 ⟨1, by simp [polynomial, short]⟩

/-- The Jacobian denominator `2 y` of the double has depth `0`. -/
example (h2 : (2 : K) ≠ 0) : IsXMul a b 1 (ofX a b (xPoly a b 1).1) (((2 : K) • fnY a b) ^ 2) := by
  have e : ((2 : K) • fnY a b) ^ 2 = ofX a b (xPoly a b 1).2 := by
    simp only [smul_eq_ofX_mul, mul_pow, fnY_sq, xIter, xDen, map_add, map_mul, map_pow, map_ofNat,
      map_one]
    ring
  rw [e]
  exact isXMul_xPoly h2 1

/-- STATUS: From `x, y, x²` the least multiplicative depth for `x(2ᵏ⁺¹ P)` is exactly `2 k + 1`:
the first doubling takes one level only. -/
theorem isLeast_depth_tangent (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) :
    IsLeast {t | ∃ u ∈ Depth (affineInputs a b ⊔ Submodule.span K {fnX a b ^ 2}) t,
      ∃ v ∈ Depth (affineInputs a b ⊔ Submodule.span K {fnX a b ^ 2}) t, IsXMul a b (k + 1) u v}
      (2 * k + 1) := by
  refine ⟨?_, fun t ⟨_, hu, _, _, h⟩ => by
    have := two_mul_le_depth_tangent h2 hD hu h
    omega⟩
  set V₀ := affineInputs a b ⊔ Submodule.span K {fnX a b ^ 2}
  suffices h : ofX a b (xPoly a b (k + 1)).1 ∈ Depth V₀ (2 * k + 1) ∧
      ofX a b (xPoly a b (k + 1)).2 ∈ Depth V₀ (2 * k + 1) from
    ⟨_, h.1, _, h.2, isXMul_xPoly h2 _⟩
  induction k with
  | succ k ih => exact xNum_xDen_mem_depth ih.1 ih.2
  | zero =>
    have h1 : (1 : Fn a b) ∈ Depth V₀ 0 := Submodule.mem_sup_left (Submodule.subset_span (by simp))
    have hx : fnX a b ∈ Depth V₀ 0 := Submodule.mem_sup_left (Submodule.subset_span (by simp))
    have hy : fnY a b ∈ Depth V₀ 0 := Submodule.mem_sup_left (Submodule.subset_span (by simp))
    have hs : fnX a b ^ 2 ∈ Depth V₀ 0 := Submodule.mem_sup_right (Submodule.subset_span rfl)
    constructor
    · convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Depth.mul_mem hs hs) (Submodule.smul_mem _ (-2 * a) (Depth.mul_mem hs h1)))
        (Submodule.smul_mem _ (-8 * b) (Depth.mul_mem hx h1)))
        (Submodule.smul_mem _ (a ^ 2) (Depth.mul_mem h1 h1)) using 1
      simp only [xIter, xNum, fnX, smul_eq_ofX_mul, map_add, map_sub, map_mul, map_neg, map_pow,
        map_ofNat, map_one]
      ring
    · convert Submodule.smul_mem _ 4 (Depth.mul_mem hy hy) using 1
      simp only [xIter, xDen, ← pow_two, fnY_sq, smul_eq_ofX_mul, map_add, map_mul, map_pow,
        map_ofNat, map_one]
      ring

/-! ## The bound as a statement about points -/

/-- The value of a function at a finite point. -/
noncomputable def valueAt {P : Pt a b} {x y : K} (h : IsAff P x y) : Fn a b →+* K :=
  AdjoinRoot.evalEval ((short_equation_iff x y).2 h.eqn)

section
variable {P : Pt a b} {x y : K} (h : IsAff P x y)

theorem valueAt_ofX (p : K[X]) : valueAt h (ofX a b p) = p.eval x := by
  exact (AdjoinRoot.evalEval_mk ((short_equation_iff x y).2 h.eqn) (C p)).trans (evalEval_C ..)

theorem valueAt_fnX : valueAt h (fnX a b) = x := by simp [fnX, valueAt_ofX]

theorem valueAt_fnY : valueAt h (fnY a b) = y := by
  exact (AdjoinRoot.evalEval_mk ((short_equation_iff x y).2 h.eqn) Y).trans (evalEval_X ..)

theorem valueAt_smul (c : K) (f : Fn a b) : valueAt h (c • f) = c * valueAt h f := by
  rw [smul_eq_ofX_mul, map_mul, valueAt_ofX, eval_C]

end

theorem dvd_norm (f : Fn a b) : f ∣ ofX a b (Algebra.norm K[X] f) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have e : p • (1 : Fn a b) + q • CoordinateRing.mk (short a b) Y
      = CoordinateRing.mk (short a b) (C p + C q * Y) := by
    simp only [CoordinateRing.smul, map_add, map_mul, mul_one]
  have := (CoordinateRing.coe_norm_smul_basis (W' := short a b) p q).trans (map_mul _ _ _)
  rw [← e] at this
  exact ⟨_, this⟩

/-- A function has no more zeros than the order of its pole. -/
theorem eq_zero_of_zeros {f : Fn a b} (S : Finset K) (hS : pole f < S.card)
    (h : ∀ x ∈ S, ∃ (y : K) (P : Pt a b) (hP : IsAff P x y), valueAt hP f = 0) : f = 0 := by
  by_contra h0
  refine norm_ne_zero h0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx => ?_) hS)
  obtain ⟨y, P, hP, e⟩ := h x hx
  obtain ⟨g, hg⟩ := dvd_norm f
  rw [← valueAt_ofX hP, hg, map_mul, e, zero_mul]

/-- STATUS: Let `u` and `v ≠ 0` be functions of multiplicative depth at most `t` in `x, y` on an
elliptic curve in characteristic not 2, and `e ≥ 1`. If `u(P) = x(2ᵏ P) v(P)ᵉ` at points `P` with
`2 (e + 1) 4ᵏ` different `x`-coordinates, then `t ≥ 2 k`. (`e = 1`: projective output, `e = 2`:
Jacobian output.) -/
theorem two_mul_le_depth_of_points [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {k t e : ℕ} (he : 1 ≤ e) {u v : Fn a b}
    (hu : u ∈ Depth (affineInputs a b) t) (hv : v ∈ Depth (affineInputs a b) t) (hv0 : v ≠ 0)
    (S : Finset K) (hS : 2 * (e + 1) * 4 ^ k ≤ S.card)
    (h : ∀ x ∈ S, ∃ (y : K) (P : Pt a b) (hP : IsAff P x y) (x' y' : K), IsAff (2 ^ k • P) x' y' ∧
      valueAt hP u = x' * valueAt hP v ^ e) : 2 * k ≤ t := by
  by_contra hlt
  refine hlt (two_mul_le_depth (v := v ^ e) h2 hD hu ⟨pow_ne_zero e hv0, sub_eq_zero.1 ?_⟩)
  refine eq_zero_of_zeros S (lt_of_lt_of_le ?_ hS) fun x hx => ?_
  · obtain ⟨dA, dB, -⟩ := natDegree_xPoly (a := a) (b := b) h2 k
    have h₄ : 2 ^ (t + 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_mul, pow_succ] at h₄
    norm_num at h₄
    have ht : 0 < 2 ^ t := by positivity
    have du := pole_le_of_depth pole_affineInputs hu
    have dv := pole_le_of_depth pole_affineInputs hv
    refine (pole_sub_le _ _).trans_lt (max_lt ((pole_mul_le _ _).trans_lt ?_)
      ((pole_mul_le _ _).trans_lt ?_))
    · rw [pole_ofX]
      nlinarith
    · rw [pole_ofX, pole_pow, dA]
      have : e * pole v < e * (2 * 4 ^ k) := Nat.mul_lt_mul_of_pos_left (by omega) he
      nlinarith
  · obtain ⟨y, P, hP, x', y', hP', e⟩ := h x hx
    refine ⟨y, P, hP, ?_⟩
    obtain ⟨e₁, e₂⟩ := map_xIter (evalRingHom x) (C a) (C b) X k
    simp only [coe_evalRingHom, eval_C, eval_X] at e₁ e₂
    rw [map_sub, map_mul, map_mul, map_pow, valueAt_ofX, valueAt_ofX, e, e₁, e₂,
      ← xIter_spec hP k hP']
    ring

/-- The functions `Aₖ, Bₖ`, of depth `2 k`, satisfy the condition at every point. -/
example [DecidableEq K] {P : Pt a b} {x y x' y' : K} (hP : IsAff P x y) (k : ℕ)
    (h : IsAff (2 ^ k • P) x' y') :
    valueAt hP (ofX a b (xPoly a b k).1) = x' * valueAt hP (ofX a b (xPoly a b k).2) ^ 1 := by
  obtain ⟨e₁, e₂⟩ := map_xIter (evalRingHom x) (C a) (C b) X k
  simp only [coe_evalRingHom, eval_C, eval_X] at e₁ e₂
  rw [valueAt_ofX, valueAt_ofX, e₁, e₂, pow_one, xIter_spec hP k h]

end NistP.LowerBound
