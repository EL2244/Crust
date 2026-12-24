import NistP.Formulas.LowerBound.CurveSteps
import NistP.Formulas.LowerBound.Reductions
import NistP.Formulas.LowerBound.FixedA
import Mathlib.Algebra.MvPolynomial.Funext
import NistP.Spec.Curve
import NistP.Spec.Count
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.FieldTheory.Separable

/-!
# Six reductions are the least on one curve

The model is that of `NistP.Formulas.LowerBound.Sums`: a step is a sum of any number of products of known values under one
reduction, and linear combinations are free. Now the curve `y² = x³ + a x + b` is fixed, with `a b ≠ 0`, in
characteristic not 2 or 3, and the program may use its equation and any constants of the field. The inputs are `X = x Z²`, `N = 2 y Z³`, `L = (3 x² + a) Z⁴` and `Z`, for a general
point `(x, y)` and a free `Z`. The same four values of the double need six steps, at any scale, and over any
denominator if the curve is smooth. This holds on P-384 and P-521 for programs that are right at the points over the prime
field.

**The proof.** Values are polynomials in `Z` over the functions on the curve, and the degree in `Z` is the weight. At a
constant scale `N Z` is a product of inputs and can be taken first. Comparing top parts, the next step is no target and
leads with `N²` or has weight five, the one after it gives `X'` only, and the next neither `N'` nor `L'`. At a scale of
positive weight the first step is no target, the second gives `Z'` only, and the third nothing more.

**Not covered.** `a = 0` or `b = 0`, a fixed `Z` (at `Z = 1` three steps are enough), other or longer states, several doublings together, unreduced factors, values handed on
unreduced, division, branches.
-/
namespace NistP.LowerBound

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)
local notation "T" => (Polynomial.X : Polynomial (Fn a b))

/-- `X = x Z²` for the general point `(x, y)` of the curve; the variable of the polynomials is `Z`. -/
noncomputable def curveX (a b : K) : (Fn a b)[X] := C (fnX a b) * X ^ 2
/-- `N = 2 y Z³`. -/
noncomputable def curveN (a b : K) : (Fn a b)[X] := C (fnN a b) * X ^ 3
/-- `L = (3 x² + a) Z⁴`. -/
noncomputable def curveL (a b : K) : (Fn a b)[X] := C (fnL a b) * X ^ 4
/-- What is free: linear combinations of `1, X, N, L, Z`. -/
noncomputable def curveInputs (a b : K) : Submodule K (Fn a b)[X] :=
  Submodule.span K {1, curveX a b, curveN a b, curveL a b, X}

local notation "sX" => curveX a b
local notation "sN" => curveN a b
local notation "sL" => curveL a b

theorem curve_targets : dblX sX sN sL = C φ * T ^ 8 ∧ dblN sX sN sL = C ν * T ^ 12 ∧ dblL sX sN sL = C lam * T ^ 16 := by
  simp only [← dblX_fn, ← dblN_fn, ← dblL_fn, curveX, curveN, curveL, dblX, dblN, dblL, map_add, map_sub, map_mul,
    map_pow, map_ofNat]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem IsLow.add {m : Fn a b} {g g' : (Fn a b)[X]} (c : K) (h : IsLow m g) (h' : IsLow m g') : IsLow m (c • g + g') := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  obtain ⟨d', k0, k1, k2, k3, k4, k5, f0, f1, f2, f3, f4⟩ := h'
  refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans d) d'), c * c0 + k0, c * c1 + k1,
    c * c2 + k2, c * c3 + k3, c * c4 + k4, c * c5 + k5, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [coeff_add, coeff_smul, Algebra.smul_def (A := Fn a b), e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, map_add,
    map_mul] <;> ring

theorem isLow_inputs (m : Fn a b) : ∀ g ∈ curveInputs a b, IsLow m g := fun g hg => by
  have zero : IsLow m (0 : (Fn a b)[X]) := ⟨by simp, 0, 0, 0, 0, 0, 0, by simp⟩
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, 1, 0, 0, 0, 0, 0, by simp [coeff_one]⟩
    · exact ⟨(natDegree_C_mul_X_pow_le _ _).trans (by omega), 0, 0, 1, 0, 0, 0, by simp [curveX]⟩
    · exact ⟨(natDegree_C_mul_X_pow_le _ _).trans (by omega), 0, 0, 0, 1, 0, 0, by simp [curveN]⟩
    · exact ⟨natDegree_C_mul_X_pow_le _ _, 0, 0, 0, 0, 1, 0, by simp [curveL]⟩
    · exact ⟨natDegree_X_le.trans (by omega), 0, 1, 0, 0, 0, 0, by simp [coeff_X]⟩
  | zero => exact zero
  | add g g' _ _ hg hg' => simpa using hg.add 1 hg'
  | smul c g _ hg => simpa using hg.add c zero

/-- The coefficient of `Zⁱ` has a pole of order at most `i`. -/
def InCone (g : (Fn a b)[X]) : Prop := ∀ i, pole (g.coeff i) ≤ i

theorem pole_zero : pole (0 : Fn a b) = 0 := by rw [← map_zero (algebraMap K (Fn a b)), pole_algebraMap]

theorem InCone.add {g g' : (Fn a b)[X]} (h : InCone g) (h' : InCone g') : InCone (g + g') := fun i => by
  rw [coeff_add]; exact (pole_add_le _ _).trans (max_le (h i) (h' i))

theorem InCone.mul {g g' : (Fn a b)[X]} (h : InCone g) (h' : InCone g') : InCone (g * g') := fun i => by
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun y => pole y ≤ i) (fun y y' hy hy' => (pole_add_le _ _).trans (max_le hy hy'))
    (by simp [pole_zero]) fun p hp => (pole_mul_le _ _).trans ?_
  have := h p.1
  have := h' p.2
  have := Finset.mem_antidiagonal.1 hp
  omega

theorem inCone_monomial {g : Fn a b} {j : ℕ} (h : pole g ≤ j) : InCone (C g * T ^ j) := fun i => by
  rw [coeff_C_mul_X_pow]
  split_ifs with e
  · omega
  · simp [pole_zero]

/-- A polynomial in `X, N, L, Z` as a value on the curve. -/
noncomputable def onCurve (a b : K) : B K →ₐ[K] (Fn a b)[X] :=
  MvPolynomial.aeval ![curveX a b, curveN a b, curveL a b, X]

theorem onCurve_inputs : ∀ g ∈ inputs K (Fin 4), onCurve a b g ∈ curveInputs a b := fun _ hg =>
  (Submodule.span_le (p := (curveInputs a b).comap (onCurve a b).toLinearMap)).2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by fin_cases i <;> simp [onCurve])) hg

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem inCone_onCurve (p : B K) : InCone (onCurve a b p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [onCurve] using inCone_monomial (a := a) (b := b) (g := ι c) (j := 0) (pole_algebraMap c).le
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i
    · simpa [onCurve, curveX] using inCone_monomial (a := a) (b := b) pole_fnX.le
    · simpa [onCurve, curveN] using inCone_monomial (a := a) (b := b) (pole_fnN h2).le
    · simpa [onCurve, curveL] using inCone_monomial (a := a) (b := b) (pole_fnL h3).le
    · simpa [onCurve] using inCone_monomial (a := a) (b := b) (g := 1) (j := 1) (by simp [pole])

theorem ReachSum.inCone {k : ℕ} {W : Submodule K (Fn a b)[X]} (h : ReachSum (curveInputs a b) k W) :
    ∀ g ∈ W, InCone g := by
  have : W ≤ LinearMap.range (onCurve a b).toLinearMap := by
    induction h with
    | base =>
      refine Submodule.span_le.2 ?_
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨1, by simp⟩, ⟨.X 0, by simp [onCurve]⟩, ⟨.X 1, by simp [onCurve]⟩, ⟨.X 2, by simp [onCurve]⟩,
        ⟨.X 3, by simp [onCurve]⟩]
    | step _ hw ih =>
      refine sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mul_le.2 ?_ hw))
      intro g hg g' hg'
      obtain ⟨p, rfl⟩ := ih hg
      obtain ⟨p', rfl⟩ := ih hg'
      exact ⟨p * p', by simp⟩
  intro g hg
  obtain ⟨p, rfl⟩ := this hg
  exact inCone_onCurve h2 h3 p

variable (ha : a ≠ 0) (hb : b ≠ 0) {k : ℕ} {W : Submodule K (Fn a b)[X]}
include ha hb

theorem six_le_const (h : ReachSum (curveInputs a b) k W) (hX : C φ * T ^ 8 ∈ W) (hN : C ν * T ^ 12 ∈ W)
    (hL : C lam * T ^ 16 ∈ W) (hZ : C n * T ^ 4 ∈ W) : 6 ≤ k := by
  obtain ⟨j, V, rfl, hV, hm⟩ := h.map_save (RingHom.id _) id (fun _ _ => rfl)
    (W₀ := curveInputs a b ⊔ Submodule.span K {C n * T ^ 4}) (fun _ hy => Submodule.mem_sup_left hy) hZ
    (fun h₀ => by
      obtain ⟨-, -, -, -, -, c, _, -, -, -, -, e⟩ := isLow_inputs 0 _ h₀
      have := (indep_six h2 h3 ha hb (s1 := 0) (s2 := 0) (s3 := -c) (s4 := 0) (s5 := 1) (by
        simp only [coeff_C_mul_X_pow, if_true] at e
        simp only [map_zero, map_neg, map_one]
        linear_combination e)).2.2.2.2
      exact one_ne_zero this)
    (new_mem _ _)
  have low : ∀ g ∈ curveInputs a b ⊔ Submodule.span K {C n * T ^ 4}, IsLow n g := fun g hg => by
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hg
    exact IsLow.add c ⟨natDegree_C_mul_X_pow_le _ _, 0, 0, 0, 0, 0, 1, by simp⟩ (isLow_inputs n v hv)
  have h1 : (1 : (Fn a b)[X]) ∈ curveInputs a b ⊔ Submodule.span K {C n * T ^ 4} :=
    Submodule.mem_sup_left (Submodule.subset_span (by simp))
  generalize curveInputs a b ⊔ Submodule.span K {C n * T ^ 4} = V₁ at *
  by_contra hk
  obtain ⟨U, hU, le⟩ := hV.pad (j := 2 + 2) (by omega)
  obtain ⟨V₂, h₂, h'⟩ := hU.split
  obtain ⟨V₃, h₃, h''⟩ := ReachSum.split (i := 1) (k := 1) h'
  obtain ⟨c, hc, hr⟩ := h'.exists_relation (m := 3) (by omega) ![C φ * T ^ 8, C ν * T ^ 12, C lam * T ^ 16]
    fun i => by fin_cases i; exacts [le (hm _ hX), le (hm _ hN), le (hm _ hL)]
  obtain ⟨d, hd, hr'⟩ := h''.exists_relation (m := 2) (by omega) ![C ν * T ^ 12, C lam * T ^ 16]
    fun i => by fin_cases i; exacts [le (hm _ hN), le (hm _ hL)]
  rw [Fin.sum_univ_three] at hr
  rw [Fin.sum_univ_two] at hr'
  obtain ⟨W₂, w', h₁, hw', rfl⟩ := h₂.succ_inv
  obtain ⟨_, w, h₀, hw, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨hα, hβ, hγ⟩ := second_step h2 h3 ha hb low hw (step_le_mul (Submodule.mem_sup_left h1) hw' hr)
  have hγ0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i <;> assumption)
  obtain ⟨d5, d6, κ, w6⟩ := hγ hγ0
  rw [hα, hβ, zero_smul, zero_smul, add_zero, add_zero, Submodule.smul_mem_iff _ hγ0] at hr
  have le₂ := step_le hr fun h => by
    have := natDegree_step_le (fun g hg => (low g hg).1.trans (by omega)) d6 _ h
    simp only [Matrix.cons_val_zero] at this
    rw [natDegree_C_mul_X_pow _ _ dX_ne_zero] at this
    omega
  obtain ⟨_, w'', h₀, hw'', rfl⟩ := h₃.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨e₁, e₂⟩ := third_step_curve h2 h3 ha hb low d5 d6 w6 (mul_le_mul' le₂ le₂
    (step_le_mul (Submodule.mem_sup_left (Submodule.mem_sup_left h1)) hw'' hr'))
  exact hd (by ext i; fin_cases i <;> assumption)

theorem six_le_scaled {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree)
    (h : ReachSum (curveInputs a b) k W) (hX : C φ * s ^ 2 ∈ W) (hN : C ν * s ^ 3 ∈ W) (hL : C lam * s ^ 4 ∈ W)
    (hZ : C n * s ∈ W) : 6 ≤ k := by
  have h1 : (1 : (Fn a b)[X]) ∈ curveInputs a b := Submodule.subset_span (by simp)
  by_contra hk
  obtain ⟨U, hU, le⟩ := h.pad (j := 2 + 3) (by omega)
  obtain ⟨V₂, h₂, h'⟩ := hU.split
  obtain ⟨V₃, h₃, h''⟩ := ReachSum.split (i := 1) (k := 2) h'
  obtain ⟨c, hc, hr⟩ := h'.exists_relation (m := 4) (by omega) ![C n * s, C φ * s ^ 2, C ν * s ^ 3, C lam * s ^ 4]
    fun i => by fin_cases i; exacts [le hZ, le hX, le hN, le hL]
  obtain ⟨d, hd, hr'⟩ := h''.exists_relation (m := 3) (by omega) ![C φ * s ^ 2, C ν * s ^ 3, C lam * s ^ 4]
    fun i => by fin_cases i; exacts [le hX, le hN, le hL]
  rw [Fin.sum_univ_four] at hr
  rw [Fin.sum_univ_three] at hr'
  obtain ⟨W₁, w', h₁, hw', rfl⟩ := h₂.succ_inv
  obtain ⟨_, w, h₀, hw, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨e₁, e₂, e₃, hω⟩ := first_scaled h2 h3 ha hb (isLow_inputs 0) hw hδ hp (c0 := c 0) (c1 := c 1) (c2 := c 2)
    (c3 := c 3) (step_le_mul (Submodule.mem_sup_left h1) hw' hr)
  have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i <;> assumption)
  rw [e₁, e₂, e₃, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, Submodule.smul_mem_iff _ hc0] at hr
  have low := natDegree_step_le (d := s.natDegree - 1) (V := curveInputs a b) (w := w)
    (fun g hg => (isLow_inputs 0 g hg).1.trans (by omega)) (by have := hω hc0; omega)
  have le₂ := step_le hr fun h => by
    have := low _ h
    simp only [Matrix.cons_val_zero] at this
    rw [natDegree_C_mul (fnN_ne_zero h2)] at this
    omega
  obtain ⟨_, w'', h₀, hw'', rfl⟩ := h₃.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨f₁, f₂, f₃⟩ := second_scaled h2 h3 ha hb (by omega) low (c1 := d 0) (c2 := d 1) (c3 := d 2) (by
    rw [combS, zero_smul, zero_add]
    exact mul_le_mul' le₂ le₂ (step_le_mul (Submodule.mem_sup_left (Submodule.mem_sup_left h1)) hw'' hr'))
  exact hd (by ext i; fin_cases i <;> assumption)

theorem six_le_of_factor {s : (Fn a b)[X]} (hs : s ≠ 0) (h : ReachSum (curveInputs a b) k W) (hX : C φ * s ^ 2 ∈ W)
    (hN : C ν * s ^ 3 ∈ W) (hL : C lam * s ^ 4 ∈ W) (hZ : C n * s ∈ W) : 6 ≤ k := by
  have cone := h.inCone h2 h3 _ hX
  have key : ∀ i, s.coeff i ≠ 0 → (s ^ 2).coeff (2 * i) = s.coeff i ^ 2 → pole (s.coeff i) + 4 ≤ i := fun i hi e => by
    have := cone (2 * i)
    rw [coeff_C_mul, e, pole_mul dX_ne_zero (pow_ne_zero 2 hi), pole_pow, pole_ofX, natDegree_dX] at this
    omega
  have top := key s.natDegree (leadingCoeff_ne_zero.2 hs) (coeff_pow_of_natDegree_le le_rfl)
  have bot := key s.natTrailingDegree (trailingCoeff_nonzero_iff_nonzero.2 hs) (by
    rw [pow_two, two_mul, coeff_mul_natTrailingDegree_add_natTrailingDegree, pow_two]; rfl)
  rcases le_or_gt 5 s.natDegree with hδ | hδ
  · exact six_le_scaled h2 h3 ha hb hδ top h hX hN hL hZ
  have d4 : s.natDegree = 4 := by omega
  rw [d4] at top
  obtain ⟨c, r, e, hr⟩ := of_pole_le_two (t := s.coeff 4) (by omega)
  rw [hr (by omega), map_zero, zero_mul, add_zero] at e
  obtain rfl : s = c • T ^ 4 := by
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
  exact six_le_const h2 h3 ha hb h hX hN hL hZ

/-- STATUS: On one curve `y² = x³ + a x + b` with `a b ≠ 0`, over any field of characteristic not 2 or 3, a division-free
program that computes `u² X', u³ N', u⁴ L', u N Z` from `X, N, L, Z` of a general point, for any scale `u ≠ 0` (a polynomial in
`Z` over the functions on the curve), needs at least six reductions, however many products are added up before each. -/
theorem six_reductions_le_on_curve {u : (Fn a b)[X]} (hu : u ≠ 0) (h : ReachSum (curveInputs a b) k W)
    (hX : u ^ 2 * dblX sX sN sL ∈ W) (hN : u ^ 3 * dblN sX sN sL ∈ W) (hL : u ^ 4 * dblL sX sN sL ∈ W)
    (hZ : u * sN * T ∈ W) : 6 ≤ k := by
  obtain ⟨eX, eN, eL⟩ := curve_targets (a := a) (b := b)
  refine six_le_of_factor h2 h3 ha hb (s := u * T ^ 4) (mul_ne_zero hu (pow_ne_zero _ X_ne_zero)) h ?_ ?_ ?_ ?_
  · convert hX using 1; rw [eX]; ring
  · convert hN using 1; rw [eN]; ring
  · convert hL using 1; rw [eL]; ring
  · convert hZ using 1; rw [curveN]; ring

/-- STATUS: On such a curve six is exactly the least number of reductions for `X', N', L', N Z`. -/
theorem isLeast_six_reductions_on_curve : IsLeast {k | ∃ W, ReachSum (curveInputs a b) k W ∧
    dblX sX sN sL ∈ W ∧ dblN sX sN sL ∈ W ∧ dblL sX sN sL ∈ W ∧ sN * T ∈ W} 6 := by
  refine ⟨?_, fun _ ⟨_, h, hX, hN, hL, hZ⟩ => six_reductions_le_on_curve h2 h3 ha hb one_ne_zero h (by simpa using hX)
    (by simpa using hN) (by simpa using hL) (by simpa using hZ)⟩
  obtain ⟨W, hW, hm⟩ := (isLeast_six_reductions h2 h3).1
  obtain ⟨V, hV, hm'⟩ := hW.map (onCurve a b).toRingHom id (fun c y => by simp) onCurve_inputs
  refine ⟨V, hV, by simpa [onCurve, dblX, map_ofNat] using hm' _ (hm (dblX (.X 0) (.X 1) (.X 2)) (by simp)),
    by simpa [onCurve, dblN, map_ofNat] using hm' _ (hm (dblN (.X 0) (.X 1) (.X 2)) (by simp)),
    by simpa [onCurve, dblL, dblN, map_ofNat] using hm' _ (hm (dblL (.X 0) (.X 1) (.X 2)) (by simp)), ?_⟩
  have := hm' _ (hm (.X 1 * .X 3) (by simp))
  rw [map_mul] at this
  simpa [onCurve] using this

omit h3 ha hb in
/-- On a smooth curve `n` divides what it divides a power of. -/
theorem isRadical_fnN (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : IsRadical n := by
  obtain ⟨F, hF⟩ : ∃ F : K[X], F = X ^ 3 + C a * X + C b := ⟨_, rfl⟩
  have hy : fnY a b ^ 2 = ofX a b F := hF ▸ fnY_sq
  have sq : Squarefree F := Separable.squarefree ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C 27 * C b - C 18 * C a * X),
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (C 6 * C a * X ^ 2 - C 9 * C b * X + C 4 * C a ^ 2), by
      have : (C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ : K[X]) * C (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hD, map_one]
      rw [← this, hF]
      simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X, map_add, map_mul,
        map_pow, map_ofNat, map_natCast, Nat.cast_ofNat]
      ring⟩
  have u : IsUnit (2 : Fn a b) := by simpa [map_ofNat] using (Ne.isUnit h2).map (algebraMap K (Fn a b))
  refine (isRadical_iff_pow_one_lt 2 one_lt_two).2 fun g hg => ?_
  rw [fnN, u.mul_left_dvd] at hg ⊢
  obtain ⟨p, q, rfl⟩ := exists_parts g
  obtain ⟨g', hg'⟩ := hg
  obtain ⟨r, s, hs⟩ := exists_parts (g' - 2 * ofX a b p * ofX a b q - ofX a b q ^ 2 * fnY a b)
  obtain ⟨r', rfl⟩ : F ∣ p := sq.isRadical 2 p ⟨s, sub_eq_zero.1 (parts_eq_zero (a := a) (b := b) (q := -r) (by
    simp only [map_sub, map_mul, map_pow, map_neg, ← hy]
    linear_combination hg' + fnY a b * hs)).1⟩
  exact ⟨fnY a b * ofX a b r' + ofX a b q, by rw [map_mul, ← hy]; ring⟩

omit h3 ha hb in
/-- Four values that stand for the double differ from the targets by a scale. -/
theorem exists_factor (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {pX pN pL pZ : (Fn a b)[X]} (hZ : pZ ≠ 0)
    (hX : pX * (-(sN * T)) ^ 2 = dblX sX sN sL * pZ ^ 2) (hN : pN * (-(sN * T)) ^ 3 = dblN sX sN sL * pZ ^ 3)
    (hL : pL * (-(sN * T)) ^ 4 = dblL sX sN sL * pZ ^ 4) :
    ∃ s, s ≠ 0 ∧ pX = C φ * s ^ 2 ∧ pN = C ν * s ^ 3 ∧ pL = C lam * s ^ 4 ∧ pZ = -(C n * s) := by
  obtain ⟨eX, eN, eL⟩ := curve_targets (a := a) (b := b)
  rw [eX, curveN] at hX
  rw [eN, curveN] at hN
  rw [eL, curveN] at hL
  have hT : ∀ j, (T ^ j : (Fn a b)[X]) ≠ 0 := fun j => pow_ne_zero j X_ne_zero
  have e₂ : pX * C n ^ 2 = C φ * pZ ^ 2 := mul_right_cancel₀ (hT 8) (by linear_combination hX)
  have e₃ : -pN * C n ^ 3 = C ν * pZ ^ 3 := mul_right_cancel₀ (hT 12) (by linear_combination hN)
  have e₄ : pL * C n ^ 4 = C lam * pZ ^ 4 := mul_right_cancel₀ (hT 16) (by linear_combination hL)
  have cop : IsCoprime n φ := by
    have : IsCoprime n l := ⟨ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (27 * ι b - 18 * ι a * x) * n,
      ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * 4 * (6 * ι a * x ^ 2 - 9 * ι b * x + 4 * ι a ^ 2), by
        have : ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * ι (4 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (fun h => mul_ne_zero h2 h2 (by linear_combination h)) hD),
            map_one]
        rw [← this, mul_assoc _ n n, ← pow_two, fnN_sq, fnL]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring⟩
    rw [← dblX_fn, show dblX x n l = l ^ 2 + n * (-2 * n * x) by rw [dblX]; ring]
    exact this.pow_right.add_mul_left_right _
  have dvd : C n ∣ pZ ^ 2 := (cop.map (C : Fn a b →+* _)).dvd_of_dvd_mul_left ⟨pX * C n, by linear_combination -e₂⟩
  obtain ⟨s, rfl⟩ : C n ∣ pZ := by
    let π := Ideal.Quotient.mk (Ideal.span {n})
    have nil : IsNilpotent (pZ.map π) := ⟨2, by
      obtain ⟨r, hr⟩ := dvd
      rw [← Polynomial.map_pow, hr, Polynomial.map_mul, map_C,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul]⟩
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    obtain ⟨m, hm⟩ := Polynomial.isNilpotent_iff.1 nil i
    rw [coeff_map, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
    exact isRadical_fnN h2 hD m _ hm
  have hn : ∀ j, (C n ^ j : (Fn a b)[X]) ≠ 0 := fun j => pow_ne_zero j (C_ne_zero.2 (fnN_ne_zero h2))
  exact ⟨-s, neg_ne_zero.2 (right_ne_zero_of_mul hZ), mul_right_cancel₀ (hn 2) (by linear_combination e₂),
    mul_right_cancel₀ (hn 3) (by linear_combination -e₃), mul_right_cancel₀ (hn 4) (by linear_combination e₄), by ring⟩

/-- STATUS: On an elliptic curve with `a b ≠ 0`, in characteristic not 2 or 3, any four values `X'', N'', L'', Z''` with `Z'' ≠ 0` that stand for the same
point and tangent as `X', N', L', -N Z` need six reductions. -/
theorem six_reductions_le_on_curve_of_same_point (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (h : ReachSum (curveInputs a b) k W) {pX pN pL pZ : (Fn a b)[X]} (mX : pX ∈ W) (mN : pN ∈ W) (mL : pL ∈ W)
    (mZ : pZ ∈ W) (hZ : pZ ≠ 0) (hX : pX * (-(sN * T)) ^ 2 = dblX sX sN sL * pZ ^ 2)
    (hN : pN * (-(sN * T)) ^ 3 = dblN sX sN sL * pZ ^ 3) (hL : pL * (-(sN * T)) ^ 4 = dblL sX sN sL * pZ ^ 4) :
    6 ≤ k := by
  obtain ⟨s, hs, rfl, rfl, rfl, rfl⟩ := exists_factor h2 hD hZ hX hN hL
  exact six_le_of_factor h2 h3 ha hb hs h mX mN mL (W.neg_mem_iff.1 mZ)

omit h2 ha hb in
/-- STATUS: The bound needs a free `Z`: at `Z = 1` three reductions give `X', N', L'` on one curve, and `Z' = -N` is free. -/
theorem three_reductions_at_Z_one : ∃ W, ReachSum (Submodule.span K {1, x, n, l}) 3 W ∧ dblX x n l ∈ W ∧
    dblN x n l ∈ W ∧ dblL x n l ∈ W := by
  generalize hV : Submodule.span K {1, x, n, l} = V
  have h1 : (1 : Fn a b) ∈ V := hV ▸ Submodule.subset_span (by simp)
  have hx : x ∈ V := hV ▸ Submodule.subset_span (by simp)
  have hl : l ∈ V := hV ▸ Submodule.subset_span (by simp)
  have hq : x ^ 2 ∈ V := by
    have := V.smul_mem (3 : K)⁻¹ (V.sub_mem hl (V.smul_mem a h1))
    convert this using 1
    rw [fnL, Algebra.smul_def, Algebra.smul_def, mul_one, add_sub_cancel_right, ← mul_assoc,
      ← map_ofNat (algebraMap K (Fn a b)) 3, ← map_mul, inv_mul_cancel₀ h3, map_one, one_mul]
  have m : ∀ {U : Submodule K (Fn a b)} (c : K) {f g : Fn a b}, f ∈ U → g ∈ U → ι c * (f * g) ∈ U * U :=
    fun c f g hf hg => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c (Submodule.mul_mem_mul hf hg)
  have old : ∀ {U : Submodule K (Fn a b)} {w v : Fn a b}, v ∈ U → v ∈ U ⊔ Submodule.span K {w} :=
    fun h => Submodule.mem_sup_left h
  rw [dblX_fn, dblN_fn, dblL_fn]
  have s₁ := (ReachSum.base (V₀ := V)).step (w := ofX a b (dX a b)) (by
    convert add_mem (add_mem (add_mem (m 1 hq hq) (m (-2 * a) hq h1)) (m (-8 * b) hx h1)) (m (a ^ 2) h1 h1) using 1
    simp only [dX, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring)
  have hp := new_mem V (ofX a b (dX a b))
  have s₂ := s₁.step (w := ofX a b (dN a b)) (by
    convert add_mem (add_mem (add_mem (add_mem (add_mem (m (-2) (old hq) hp) (m (-14 * a) (old hq) (old hq)))
      (m (-56 * b) (old hq) (old hx))) (m (12 * a ^ 2) (old hq) (old h1))) (m (8 * a * b) (old hx) (old h1)))
      (m (2 * a ^ 3 + 16 * b ^ 2) (old h1) (old h1)) using 1
    simp only [dX, dN, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring)
  have s₃ := s₂.step (w := ofX a b (dL a b)) (by
    convert add_mem (add_mem (add_mem (add_mem (add_mem (m 3 (old hp) (old hp)) (m (16 * a) (old (old hq)) (old hp)))
      (m (64 * a ^ 2) (old (old hq)) (old (old hq)))) (m (160 * a * b) (old (old hq)) (old (old hx))))
      (m (32 * a ^ 2 * b) (old (old hx)) (old (old h1)))) (m (16 * a * b ^ 2) (old (old h1)) (old (old h1))) using 1
    simp only [dX, dL, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring)
  exact ⟨_, s₃, old (old hp), old (new_mem _ _), new_mem _ _⟩

/-! ## Points -/

/-- At the input `v = (X, N, L, Z)` for the point `P`: if `N Z ≠ 0`, the values of the four polynomials belong to the double
unless the last one is 0. (A program for minus the double becomes one for the double by a sign in the last value, which is
free.) -/
def RightAt [DecidableEq K] (a b : K) (pX pN pL pZ : B K) (P : Pt a b) (v : Fin 4 → K) : Prop :=
  v 1 * v 3 ≠ 0 → MvPolynomial.eval v pZ ≠ 0 →
    Over (P + P) (MvPolynomial.eval v pZ) (MvPolynomial.eval v pX) (MvPolynomial.eval v pN) ∧
      MvPolynomial.eval v pL = 3 * MvPolynomial.eval v pX ^ 2 + a * MvPolynomial.eval v pZ ^ 4

/-- Four polynomials double on the curve `y² = x³ + a x + b` over `K`: they are right at `(X, N, L, Z)` of every finite point,
and at some such input with `N Z ≠ 0` the last value is not 0. -/
def DoublesOn [DecidableEq K] (a b : K) (pX pN pL pZ : B K) : Prop :=
  (∀ (P : Pt a b) (v : Fin 4 → K), Over P (v 3) (v 0) (v 1) → v 2 = 3 * v 0 ^ 2 + a * v 3 ^ 4 →
    RightAt a b pX pN pL pZ P v) ∧
  ∃ (P : Pt a b) (v : Fin 4 → K), Over P (v 3) (v 0) (v 1) ∧ v 2 = 3 * v 0 ^ 2 + a * v 3 ^ 4 ∧ v 1 * v 3 ≠ 0 ∧
    MvPolynomial.eval v pZ ≠ 0

omit h2 h3 ha hb in
theorem eval_onCurve {P : Pt a b} {x₀ y₀ : K} (hP : IsAff P x₀ y₀) (z₀ : K) (p : B K) :
    ((onCurve a b p).map (valueAt hP)).eval z₀
      = MvPolynomial.eval ![x₀ * z₀ ^ 2, 2 * y₀ * z₀ ^ 3, (3 * x₀ ^ 2 + a) * z₀ ^ 4, z₀] p := by
  have hc : ∀ c : K, valueAt hP (ι c) = c := fun c => by rw [← ofX_C, valueAt_ofX, eval_C]
  induction p using MvPolynomial.induction_on with
  | C c => simp [onCurve, Polynomial.algebraMap_apply, hc]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, eval_mul, hp, map_mul]
    congr 1
    fin_cases i <;> simp [onCurve, curveX, curveN, curveL, fnN, fnL, valueAt_fnX, valueAt_fnY, hc, map_ofNat]

omit ha hb in
/-- Polynomials of bounded weight that are right at enough points, for enough values of `Z`, are right as functions. -/
theorem same_point_of_grid [DecidableEq K] {pX pN pL pZ : B K} (hZ : onCurve a b pZ ≠ 0) {d : ℕ}
    (dX : (onCurve a b pX).natDegree ≤ d) (dN : (onCurve a b pN).natDegree ≤ d) (dL : (onCurve a b pL).natDegree ≤ d)
    (dZ : (onCurve a b pZ).natDegree ≤ d) (S S' : Finset K) (hS : 5 * d + 20 < S.card) (hS' : 5 * d + 20 < S'.card)
    (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀ ∧ ∀ z₀ ∈ S',
      RightAt a b pX pN pL pZ P ![x₀ * z₀ ^ 2, 2 * y₀ * z₀ ^ 3, (3 * x₀ ^ 2 + a) * z₀ ^ 4, z₀]) :
    onCurve a b pX * (-(sN * T)) ^ 2 = dblX sX sN sL * onCurve a b pZ ^ 2 ∧
      onCurve a b pN * (-(sN * T)) ^ 3 = dblN sX sN sL * onCurve a b pZ ^ 3 ∧
      onCurve a b pL * (-(sN * T)) ^ 4 = dblL sX sN sL * onCurve a b pZ ^ 4 := by
  have nz : sN * T ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.2 (fnN_ne_zero h2)) (pow_ne_zero _ X_ne_zero)) X_ne_zero
  have dNZ : (sN * T).natDegree ≤ 4 := natDegree_mul_le.trans (add_le_add (natDegree_C_mul_X_pow_le _ _) natDegree_X_le)
  have key : ∀ (p g : B K) (j : ℕ), j ≤ 4 → (onCurve a b p).natDegree ≤ d → (onCurve a b g).natDegree ≤ 16 →
      (∀ (P : Pt a b) (v : Fin 4 → K), RightAt a b pX pN pL pZ P v → Over P (v 3) (v 0) (v 1) →
        v 2 = 3 * v 0 ^ 2 + a * v 3 ^ 4 → v 1 * v 3 ≠ 0 → MvPolynomial.eval v pZ ≠ 0 →
        MvPolynomial.eval v p * (-(v 1 * v 3)) ^ j = MvPolynomial.eval v g * MvPolynomial.eval v pZ ^ j) →
      onCurve a b p * (-(sN * T)) ^ j = onCurve a b g * onCurve a b pZ ^ j := fun p g j hj dp dg hv => by
    obtain ⟨G, hG⟩ : ∃ G : B K, G = .X 1 * .X 3 * pZ * (p * (-(.X 1 * .X 3)) ^ j - g * pZ ^ j) := ⟨_, rfl⟩
    have eG : onCurve a b G = sN * T * onCurve a b pZ * (onCurve a b p * (-(sN * T)) ^ j
        - onCurve a b g * onCurve a b pZ ^ j) := by simp [hG, onCurve]
    have dG : (onCurve a b G).natDegree ≤ 5 * d + 20 := by
      have d₁ : ((-(sN * T)) ^ j).natDegree ≤ _ := natDegree_pow_le
      have d₂ : (onCurve a b pZ ^ j).natDegree ≤ _ := natDegree_pow_le
      rw [natDegree_neg] at d₁
      have d₃ := Nat.mul_le_mul hj dNZ
      have d₄ := Nat.mul_le_mul hj dZ
      rw [eG]
      refine natDegree_mul_le.trans (le_trans (add_le_add (natDegree_mul_le.trans (add_le_add dNZ dZ))
        ((natDegree_sub_le _ _).trans (max_le (b := _) (c := 4 * d + 16) (natDegree_mul_le.trans (by omega))
          (natDegree_mul_le.trans (by omega))))) (by omega))
    have : onCurve a b G = 0 := by
      ext1 i
      rcases lt_or_ge (onCurve a b G).natDegree i with hi | hi
      · exact coeff_eq_zero_of_natDegree_lt hi
      refine eq_zero_of_zeros S ((inCone_onCurve h2 h3 G i).trans_lt (by omega)) fun x₁ hx => ?_
      obtain ⟨y₁, P, hP₁, hgood⟩ := hP x₁ hx
      refine ⟨y₁, P, hP₁, ?_⟩
      rw [← coeff_map, eq_zero_of_natDegree_lt_card_of_eval_eq_zero' ((onCurve a b G).map (valueAt hP₁)) S'
        (fun z₁ hz₁ => ?_) (natDegree_map_le.trans_lt (by omega)), coeff_zero]
      rw [eval_onCurve]
      have hg := hgood z₁ hz₁
      generalize hv₁ : ![x₁ * z₁ ^ 2, 2 * y₁ * z₁ ^ 3, (3 * x₁ ^ 2 + a) * z₁ ^ 4, z₁] = v at hg ⊢
      simp only [hG, map_mul, map_sub, map_pow, map_neg, MvPolynomial.eval_X]
      by_cases h0 : v 1 * v 3 * MvPolynomial.eval v pZ = 0
      · rw [h0, zero_mul]
      · rw [hv P v hg ⟨x₁, y₁, hP₁, by simp [← hv₁], by simp [← hv₁]⟩ (by simp [← hv₁]; ring) (left_ne_zero_of_mul h0)
          (right_ne_zero_of_mul h0), sub_self, mul_zero]
    rw [eG] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero nz hZ))
  obtain ⟨eX, eN, eL⟩ := curve_targets (a := a) (b := b)
  have oX : onCurve a b (dblX (.X 0) (.X 1) (.X 2)) = dblX sX sN sL := by simp [onCurve, dblX, map_ofNat]
  have oN : onCurve a b (dblN (.X 0) (.X 1) (.X 2)) = dblN sX sN sL := by simp [onCurve, dblN, map_ofNat]
  have oL : onCurve a b (dblL (.X 0) (.X 1) (.X 2)) = dblL sX sN sL := by simp [onCurve, dblL, dblN, map_ofNat]
  refine ⟨oX ▸ key _ _ 2 (by omega) dX ?_ fun P v hg hP hl hn hz => ?_,
    oN ▸ key _ _ 3 (by omega) dN ?_ fun P v hg hP hl hn hz => ?_,
    oL ▸ key _ _ 4 (by omega) dL ?_ fun P v hg hP hl hn hz => ?_⟩
  · rw [oX, eX]; exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rotate_left
  · rw [oN, eN]; exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rotate_left
  · rw [oL, eL]; exact natDegree_C_mul_X_pow_le _ _
  all_goals
    obtain ⟨⟨x₁, y₁, h₁, fX, fN⟩, fL⟩ := hg hn hz
    obtain ⟨⟨x₂, y₂, h₂, gX, gN⟩, gL⟩ := double_over h2 hP hl hn
    obtain ⟨rfl, rfl⟩ := h₁.unique h₂
    simp only [dblX, dblN, dblL, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at gX gN gL ⊢
  · rw [gL, gX, fL, fX]; ring
  · rw [gX, fX]; ring
  · rw [gN, fN]; ring

omit h2 h3 ha hb in
theorem DoublesOn.ne_zero [DecidableEq K] {pX pN pL pZ : B K} (h : DoublesOn a b pX pN pL pZ) :
    onCurve a b pZ ≠ 0 := fun h0 => by
  obtain ⟨-, P₀, v₀, ⟨x₀, y₀, hP₀, eX₀, eN₀⟩, eL₀, -, hZ₀⟩ := h
  refine hZ₀ ?_
  have := eval_onCurve hP₀ (v₀ 3) pZ
  rw [h0, Polynomial.map_zero, eval_zero] at this
  rw [this]
  congr 2
  ext i; fin_cases i <;> simp [eX₀, eN₀, eL₀]
  ring

omit h2 h3 ha hb in
theorem DoublesOn.grid [DecidableEq K] {pX pN pL pZ : B K} (h : DoublesOn a b pX pN pL pZ) {S : Finset K}
    (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀) : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀ ∧
      ∀ z₀ ∈ S, RightAt a b pX pN pL pZ P ![x₀ * z₀ ^ 2, 2 * y₀ * z₀ ^ 3, (3 * x₀ ^ 2 + a) * z₀ ^ 4, z₀] :=
  fun x₀ hx => by
    obtain ⟨y₀, P, hP⟩ := hP x₀ hx
    exact ⟨y₀, P, hP, fun z₀ _ => h.1 P _ ⟨x₀, y₀, hP, by simp, by simp⟩ (by simp; ring)⟩

omit ha hb in
/-- Polynomials of bounded weight that double at enough points do so as functions. -/
theorem same_point_of_doublesOn [DecidableEq K] {pX pN pL pZ : B K} (h : DoublesOn a b pX pN pL pZ) {d : ℕ}
    (dX : (onCurve a b pX).natDegree ≤ d) (dN : (onCurve a b pN).natDegree ≤ d) (dL : (onCurve a b pL).natDegree ≤ d)
    (dZ : (onCurve a b pZ).natDegree ≤ d) (S : Finset K) (hS : 5 * d + 20 < S.card)
    (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀) : onCurve a b pZ ≠ 0 ∧
      onCurve a b pX * (-(sN * T)) ^ 2 = dblX sX sN sL * onCurve a b pZ ^ 2 ∧
      onCurve a b pN * (-(sN * T)) ^ 3 = dblN sX sN sL * onCurve a b pZ ^ 3 ∧
      onCurve a b pL * (-(sN * T)) ^ 4 = dblL sX sN sL * onCurve a b pZ ^ 4 :=
  ⟨h.ne_zero, same_point_of_grid h2 h3 h.ne_zero dX dN dL dZ S S hS hS (h.grid hP)⟩

omit h2 h3 ha hb in
theorem ReachSum.natDegree_le (h : ReachSum (curveInputs a b) k W) : ∀ g ∈ W, g.natDegree ≤ 2 ^ k * 4 :=
  h.bound (fun g => g.natDegree) (fun g g' => natDegree_add_le g g') (fun c g => natDegree_smul_le c g)
    (fun g g' => natDegree_mul_le (p := g) (q := g')) (d := 4) fun g hg => (isLow_inputs 0 g hg).1

/-- STATUS: On an elliptic curve with `a b ≠ 0` over a field of characteristic not 2 or 3, four polynomials in `X, N, L, Z`, the
last not zero on the curve, that are right at one point over each of more than 660 x-coordinates, for the same more than 660 values of
`Z`, need at least six reductions (constants of the field are free). -/
theorem six_reductions_le_of_grid [DecidableEq K] (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (S S' : Finset K)
    (hS : 660 < S.card) (hS' : 660 < S'.card) {pX pN pL pZ : B K} (hk : k ∈ EnoughSteps [pX, pN, pL, pZ])
    (hZ : onCurve a b pZ ≠ 0) (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀ ∧ ∀ z₀ ∈ S',
      RightAt a b pX pN pL pZ P ![x₀ * z₀ ^ 2, 2 * y₀ * z₀ ^ 3, (3 * x₀ ^ 2 + a) * z₀ ^ 4, z₀]) : 6 ≤ k := by
  by_contra hlt
  refine hlt ?_
  obtain ⟨W, hW, hm⟩ := hk
  obtain ⟨V, hV, hm'⟩ := hW.map (onCurve a b).toRingHom id (fun c y => by simp) onCurve_inputs
  have mem : ∀ p ∈ [pX, pN, pL, pZ], onCurve a b p ∈ V := fun p hp => hm' _ (hm p hp)
  have deg : ∀ p ∈ [pX, pN, pL, pZ], (onCurve a b p).natDegree ≤ 128 := fun p hp => (hV.natDegree_le _ (mem p hp)).trans
    (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (i := k) (j := 5) two_pos (by omega)))
  obtain ⟨hX, hN, hL⟩ := same_point_of_grid h2 h3 hZ (deg _ (by simp)) (deg _ (by simp)) (deg _ (by simp))
    (deg _ (by simp)) S S' hS hS' hP
  exact six_reductions_le_on_curve_of_same_point h2 h3 ha hb hD hV (mem _ (by simp)) (mem _ (by simp))
    (mem _ (by simp)) (mem _ (by simp)) hZ hX hN hL

/-- STATUS: On an elliptic curve with `a b ≠ 0` that has points with more than 660 different x-coordinates over a field of
characteristic not 2 or 3, four polynomials in `X, N, L, Z` whose values are `(X, N, L, Z)` of the double, over any
denominator, at the points of this curve given with any `Z ≠ 0`, need at least six reductions; they may
fail by returning `Z' = 0`, but not always. -/
theorem six_reductions_le_of_doublesOn [DecidableEq K] (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (S : Finset K)
    (hS : 660 < S.card) (hP : ∀ x₀ ∈ S, ∃ (y₀ : K) (P : Pt a b), IsAff P x₀ y₀) {pX pN pL pZ : B K}
    (hk : k ∈ EnoughSteps [pX, pN, pL, pZ]) (h : DoublesOn a b pX pN pL pZ) : 6 ≤ k :=
  six_reductions_le_of_grid h2 h3 ha hb hD S S hS hS hk h.ne_zero (h.grid hP)

omit h3 ha hb in
/-- STATUS: The targets `X', N', L', -N Z` double on every curve that has a finite point whose order is not two. -/
theorem doublesOn_targets [DecidableEq K] {P : Pt a b} {x₀ y₀ : K} (hP : IsAff P x₀ y₀) (hy : y₀ ≠ 0) :
    DoublesOn a b (dblX (.X 0) (.X 1) (.X 2)) (dblN (.X 0) (.X 1) (.X 2)) (dblL (.X 0) (.X 1) (.X 2))
      (-(.X 1 * .X 3)) := by
  refine ⟨fun P v hP hl hn _ => ?_, P, ![x₀, 2 * y₀, 3 * x₀ ^ 2 + a, 1], ⟨x₀, y₀, hP, by simp, by simp⟩, by simp,
    by simp [h2, hy], by simp [h2, hy]⟩
  simpa [dblX, dblN, dblL] using double_over h2 hP hl hn

/-! ## A fixed `a` and a free `b` -/
section Fixed
open MvPolynomial (map_injective)

omit hb ha in
/-- STATUS: Over any field of characteristic not 2 or 3 and for any fixed `a ≠ 0`, with `X, N, Z` free and
`L = 3 X² + a Z⁴`, a division-free program that computes `u² X', u³ N', u⁴ L', u N Z` from `X, N, L, Z`, for any polynomial
`u ≠ 0` in `X, N, Z`, needs at least six reductions. -/
theorem six_reductions_le_of_fixed_a (a : Kˣ) {u : XNZ K} (hu : u ≠ 0) {W : Submodule K (XNZ K)}
    (h : ReachSum (fixedInputs a) k W) (hX : u ^ 2 * dblX (.X 0) (.X 1) (tangentL a) ∈ W)
    (hN : u ^ 3 * dblN (.X 0) (.X 1) (tangentL a) ∈ W) (hL : u ^ 4 * dblL (.X 0) (.X 1) (tangentL a) ∈ W)
    (hZ : u * .X 1 * .X 2 ∈ W) : 6 ≤ k := by
  -- a point over the algebraic closure where the scale is not 0, and the curve through it
  let σ := algebraMap K (AlgebraicClosure K)
  have hσ : Function.Injective σ := σ.injective
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h => h2 (hσ (by simpa [map_ofNat] using h))
  have h3' : (3 : AlgebraicClosure K) ≠ 0 := fun h => h3 (hσ (by simpa [map_ofNat] using h))
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → AlgebraicClosure K, MvPolynomial.eval v (MvPolynomial.map σ u * .X 1 * .X 2
      * (.X 1 ^ 2 - 4 * .X 0 ^ 3 - 4 * .C (σ a) * .X 0 * .X 2 ^ 4)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := MvPolynomial.funext (q := 0) fun v => (hall v).trans (map_zero _).symm
    simp only [mul_eq_zero, MvPolynomial.X_ne_zero, or_false] at h0
    rcases h0 with h0 | h0
    · exact hu (map_injective σ hσ (by simpa using h0))
    · simpa using congrArg (MvPolynomial.eval ![0, 1, 0]) h0
  simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_ne_zero_iff] at hv
  obtain ⟨⟨⟨hu', hN'⟩, hZ'⟩, hb'⟩ := hv
  obtain ⟨x₀, hx⟩ : ∃ x₀, v 0 = x₀ * v 2 ^ 2 := ⟨v 0 / v 2 ^ 2, by field_simp⟩
  obtain ⟨y₀, hy⟩ : ∃ y₀, v 1 = 2 * y₀ * v 2 ^ 3 := ⟨v 1 / (2 * v 2 ^ 3), by field_simp⟩
  obtain ⟨b, hb⟩ : ∃ b, y₀ ^ 2 = x₀ ^ 3 + σ a * x₀ + b := ⟨y₀ ^ 2 - x₀ ^ 3 - σ a * x₀, by ring⟩
  have hP : IsAff (.some x₀ y₀ (nonsingular_of_two_mul_ne_zero hb (left_ne_zero_of_mul (hy ▸ hN'))) : Pt (σ a) b)
    x₀ y₀ := ⟨_, rfl⟩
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
  refine six_reductions_le_on_curve h2' h3' (fun h => a.ne_zero (hσ (by simpa using h))) (fun h0 => hb' ?_)
    (u := ψ u) (fun h0 => hu' ?_) hV (by simpa only [dblX, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hX)
    (by simpa only [dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hN)
    (by simpa only [dblL, dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, ψx, ψn, ψl] using hm _ hL)
    (by simpa only [map_mul, ψn, ψz] using hm _ hZ)
  · rw [hx, hy]
    rw [h0] at hb
    linear_combination 4 * v 2 ^ 6 * hb
  · have := eval_onCurve hP (v 2) (MvPolynomial.rename ![0, 1, 3] (MvPolynomial.map σ u))
    rw [show onCurve (σ a) b (MvPolynomial.rename ![0, 1, 3] (MvPolynomial.map σ u)) = ψ u from rfl, h0,
      Polynomial.map_zero, eval_zero, MvPolynomial.eval_rename] at this
    rw [this]
    congr 2
    ext i; fin_cases i <;> simp [hx, hy]

omit ha hb in
/-- STATUS: For a fixed `a ≠ 0` with `b` free, in characteristic not 2 or 3, six is exactly the least number of reductions
for `X', N', L', N Z`. -/
theorem isLeast_six_reductions_of_fixed_a (a : Kˣ) : IsLeast {k | ∃ W, ReachSum (fixedInputs a) k W ∧
    dblX (.X 0) (.X 1) (tangentL a) ∈ W ∧ dblN (.X 0) (.X 1) (tangentL a) ∈ W ∧ dblL (.X 0) (.X 1) (tangentL a) ∈ W ∧
    .X 1 * .X 2 ∈ W} 6 := by
  refine ⟨?_, fun _ ⟨_, h, hX, hN, hL, hZ⟩ => six_reductions_le_of_fixed_a h2 h3 a one_ne_zero h (by simpa using hX)
    (by simpa using hN) (by simpa using hL) (by simpa using hZ)⟩
  obtain ⟨W, hW, hm⟩ := (isLeast_six_reductions h2 h3).1
  let ψ : B K →ₐ[K] XNZ K := MvPolynomial.aeval ![.X 0, .X 1, tangentL a, .X 2]
  obtain ⟨V, hV, hm'⟩ := hW.map ψ.toRingHom id (W₀ := fixedInputs a) (fun c y => by simp) fun g hg =>
    (Submodule.span_le (p := (fixedInputs a).comap ψ.toLinearMap)).2 (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by fin_cases i <;> simp [ψ])) hg
  refine ⟨V, hV, by simpa [ψ, dblX, map_ofNat] using hm' _ (hm (dblX (.X 0) (.X 1) (.X 2)) (by simp)),
    by simpa [ψ, dblN, map_ofNat] using hm' _ (hm (dblN (.X 0) (.X 1) (.X 2)) (by simp)),
    by simpa [ψ, dblL, dblN, map_ofNat] using hm' _ (hm (dblL (.X 0) (.X 1) (.X 2)) (by simp)), ?_⟩
  have := hm' _ (hm (.X 1 * .X 3) (by simp))
  rw [map_mul] at this
  simpa [ψ] using this

end Fixed

end NistP.LowerBound

namespace NistP.Curve
open NistP.LowerBound
variable (C : Curve)

theorem two_ne_zero : (2 : C.F) ≠ 0 := fun h => by
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 C.p).1 h)
  have := C.p_mod_four
  omega

theorem b_cast_ne_zero : (C.b : C.F) ≠ 0 := fun h => by
  obtain ⟨P, hP⟩ := exists_isAff_of_disc C.two_ne_zero C.disc_ne (x := 0) (y := 0) (by simp [h])
  have := (C.zsmul_eq_zero_iff hP.ne_zero 2).1 (by rw [two_zsmul]; exact hP.add_self_eq_zero_iff.2 (by simp))
  have := Int.le_of_dvd two_pos this
  have := C.n_lower
  have := Nat.pow_le_pow_right two_pos (show 1 ≤ C.bits - 1 by have := C.bits_large; omega)
  omega

/-- At most two finite points share an x-coordinate. -/
theorem exists_abscissas' :
    ∃ S : Finset C.F, C.n ≤ 2 * S.card + 1 ∧ ∀ x₀ ∈ S, ∃ (y₀ : C.F) (P : C.Point), IsAff P x₀ y₀ := by
  classical
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  refine ⟨Finset.univ.filter fun x₀ => ∃ (y₀ : C.F) (P : C.Point), IsAff P x₀ y₀, ?_, fun x₀ hx => by simpa using hx⟩
  generalize hS : (Finset.univ.filter fun x₀ => ∃ (y₀ : C.F) (P : C.Point), IsAff P x₀ y₀) = S
  refine (C.card_eq.symm.le.trans (Nat.card_le_card_of_injective (α := C.Point) _ coords_injective)).trans ?_
  rw [Finite.card_option, Nat.card_sigma, ← Finset.sum_subset S.subset_univ fun x₀ _ hx => ?_]
  · have := Finset.sum_le_card_nsmul S (fun x₀ : C.F => Nat.card {y : C.F // y ^ 2 = x₀ ^ 3 + -3 * x₀ + C.b}) 2
      fun x₀ _ => card_sqrts_le _
    rw [smul_eq_mul, mul_comm] at this
    exact Nat.succ_le_succ this
  · refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨y, hy⟩ => hx ?_⟩)
    obtain ⟨P, hP⟩ := exists_isAff_of_disc C.two_ne_zero C.disc_ne hy
    simpa [← hS] using ⟨y, P, hP⟩

/-- The curve has points with more than `m` different x-coordinates, for small `m`. -/
theorem exists_abscissas {m : ℕ} (hm : 2 * m + 1 < 2 ^ 255) :
    ∃ S : Finset C.F, m < S.card ∧ ∀ x₀ ∈ S, ∃ (y₀ : C.F) (P : C.Point), IsAff P x₀ y₀ := by
  obtain ⟨S, hS, h⟩ := C.exists_abscissas'
  have := C.n_lower
  have := Nat.pow_le_pow_right two_pos (show 255 ≤ C.bits - 1 by have := C.bits_large; omega)
  exact ⟨S, by omega, h⟩

/-- STATUS: On P-384 and P-521 (any `Curve`), four polynomials in `X, N, L, Z` over the prime field whose values are
`(X, N, L, Z)` of the double, over any denominator, at the points of the curve given with any `Z ≠ 0`, need at least
six reductions; they may fail by returning `Z' = 0`, but not always. -/
theorem six_reductions_le {pX pN pL pZ : B C.F} {k : ℕ} (hk : k ∈ EnoughSteps [pX, pN, pL, pZ])
    (h : DoublesOn (-3 : C.F) C.b pX pN pL pZ) : 6 ≤ k := by
  have ne : ∀ m : ℕ, 0 < m → m ≤ 3 → (m : C.F) ≠ 0 := fun m h0 hm h => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m C.p).1 h)
    have := C.p_lower
    have := Nat.pow_le_pow_right two_pos (show 2 ≤ C.bits - 1 by have := C.bits_large; omega)
    omega
  have h3 : (3 : C.F) ≠ 0 := by simpa using ne 3 (by omega) le_rfl
  obtain ⟨S, hS, hP⟩ := C.exists_abscissas (m := 660) (by norm_num)
  exact six_reductions_le_of_doublesOn (by simpa using ne 2 (by omega) (by omega)) h3 (neg_ne_zero.2 h3) C.b_cast_ne_zero
    C.disc_ne S hS hP hk h

/-- STATUS: On P-384 and P-521 (any `Curve`) six is exactly the least number of reductions for four such polynomials. -/
theorem isLeast_six_reductions : IsLeast {k | ∃ pX pN pL pZ : B C.F, k ∈ EnoughSteps [pX, pN, pL, pZ] ∧
    DoublesOn (-3 : C.F) C.b pX pN pL pZ} 6 := by
  refine ⟨?_, fun _ ⟨_, _, _, _, hk, h⟩ => C.six_reductions_le hk h⟩
  have big := Nat.pow_le_pow_right two_pos (show 2 ≤ C.bits - 1 by have := C.bits_large; omega)
  have ne : ∀ m : ℕ, 0 < m → m ≤ 3 → (m : C.F) ≠ 0 := fun m h0 hm h => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m C.p).1 h)
    have := C.p_lower
    omega
  have h2 : (2 : C.F) ≠ 0 := by simpa using ne 2 (by omega) (by omega)
  obtain ⟨W, hW, hm⟩ := (LowerBound.isLeast_six_reductions h2 (by simpa using ne 3 (by omega) le_rfl)).1
  refine ⟨_, _, _, _, ⟨W, hW, ?_⟩, doublesOn_targets h2 C.G_isAff fun h => ?_⟩
  · simpa using hm
  · have := Int.le_of_dvd two_pos ((C.zsmul_eq_zero_iff C.G_ne_zero 2).1
      (by rw [two_zsmul]; exact C.G_isAff.add_self_eq_zero_iff.2 (by simp [h])))
    have := C.n_lower
    omega

end NistP.Curve
