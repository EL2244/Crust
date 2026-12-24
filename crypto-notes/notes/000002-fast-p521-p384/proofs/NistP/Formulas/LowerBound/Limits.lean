import NistP.Formulas.LowerBound.CurveSeven
import NistP.Formulas.LowerBound.CurveSevenScales
import NistP.Formulas.LowerBound.Points
import NistP.Formulas.LowerBound.Quotients

/-!
# The hypotheses of the lower bounds are needed, and wrong programs are refused

Each theorem of the first part is a counterexample to a bound with one hypothesis left out or one number raised. The
second part shows programs that `DoublesOn` refuses.
-/
namespace NistP.LowerBound

variable {K : Type*} [Field K]

section Free
open MvPolynomial

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- STATUS: A scale can raise the count: at `u = X ^ 200` seven multiplications are not enough, by degree alone
(seven products reach degree 128 at most). -/
theorem seven_notMem_enough_at_scale : 7 ∉ Enough [(x ^ 200 : B K) ^ 2 * dblX x n l, (x ^ 200) ^ 3 * dblN x n l,
    (x ^ 200) ^ 4 * dblL x n l, x ^ 200 * n * z] := by
  rintro ⟨W, hW, h⟩
  have := Reach.deg hW _ (h (x ^ 200 * n * z) (by simp))
  have e : (x ^ 200 * n * z : B K) =
      monomial (Finsupp.single 0 200 + Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
    simp only [X, monomial_mul_monomial, monomial_pow, one_pow, mul_one]; simp
  rw [Deg, e, totalDegree_monomial _ one_ne_zero, Finsupp.sum_add_index', Finsupp.sum_add_index'] at this <;>
    simp at this ⊢

/-- STATUS: `seven_le_of_doubles_poly` needs a large field: over the field of five elements three multiplications give a
polynomial `Z' ≠ 0` that vanishes wherever `N Z ≠ 0`. -/
theorem three_products_over_five [Fact (Nat.Prime 5)] : ∃ pZ : B (ZMod 5), 3 ∈ Enough [0, 0, 0, pZ] ∧ pZ ≠ 0 ∧
    ∀ v : Fin 4 → ZMod 5, v 1 * v 3 ≠ 0 → eval v pZ = 0 := by
  refine ⟨1 - (n * z) ^ 4, ?_, ?_, ?_⟩
  · exact slpProducts_mem_enough (K := ZMod 5)
      ⟨4, [.const 0, .sub (.const 1) (.sq (.sq (.mul (.var 1) (.var 3))))], [4, 4, 4, 5]⟩
      (S := [0, 0, 0, 1 - (n * z) ^ 4]) (by simp [Slp.eval, Slp.runLines, Expr.eval]; ring)
  · intro h; have := congrArg (eval (0 : Fin 4 → ZMod 5)) h; simp at this
  · intro v h
    have := ZMod.pow_card_sub_one_eq_one h
    simp only [map_sub, map_one, map_pow, map_mul, eval_X]
    rw [show 5 - 1 = 4 from rfl] at this; rw [this, sub_self]

end Free

section OneCurve
open Polynomial

/-- STATUS: On one curve with `a = 0`, if `r² = 3` in the field, six multiplications give `X', N', L', N Z`. -/
theorem six_on_curve_of_a_zero {b r : K} (hr : r ^ 2 = 3) : ∃ W : Submodule K (Fn 0 b)[X],
    Reach (curveInputs 0 b) 6 W ∧ dblX (curveX 0 b) (curveN 0 b) (curveL 0 b) ∈ W ∧
      dblN (curveX 0 b) (curveN 0 b) (curveL 0 b) ∈ W ∧ dblL (curveX 0 b) (curveN 0 b) (curveL 0 b) ∈ W ∧
      curveN 0 b * X ∈ W :=
  six_products_of_a_zero hr _ _ _ _ (by simp [curveL, curveX, fnL, map_ofNat]; ring)

/-- STATUS: On one curve with `b = 0`, if `r² = -2` in the field, six multiplications give `X', N', L', N Z`. -/
theorem six_on_curve_of_b_zero {a r : K} (hr : r ^ 2 = -2) : ∃ W : Submodule K (Fn a 0)[X],
    Reach (curveInputs a 0) 6 W ∧ dblX (curveX a 0) (curveN a 0) (curveL a 0) ∈ W ∧
      dblN (curveX a 0) (curveN a 0) (curveL a 0) ∈ W ∧ dblL (curveX a 0) (curveN a 0) (curveL a 0) ∈ W ∧
      curveN a 0 * X ∈ W :=
  six_products_of_b_zero hr _ _ _ _ (by
    have h : fnY a 0 ^ 2 = fnX a 0 ^ 3 + algebraMap K _ a * fnX a 0 := by
      rw [fnY_sq]; simp [fnX, ofX]; left; rfl
    have h' := congrArg (C : Fn a 0 → (Fn a 0)[X]) h
    simp only [map_pow, map_add, map_mul] at h'
    simp only [curveL, curveX, curveN, fnL, fnN, map_mul, map_add, map_pow, map_ofNat]
    linear_combination 4 * X ^ 6 * h')

/-- STATUS: `isLeast_depth` needs a smooth curve: on `y² = x³` a doubling of `x` has depth zero. -/
theorem depth_zero_on_cusp (h2 : (2 : K) ≠ 0) : ∃ u ∈ Depth (affineInputs (0 : K) 0) 0,
    ∃ v ∈ Depth (affineInputs (0 : K) 0) 0, IsXMul 0 0 1 u v := by
  refine ⟨fnX 0 0, Submodule.subset_span (by simp), (4 : K) • 1,
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_, ?_⟩
  · have : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    simpa using this
  · rw [smul_eq_ofX_mul, mul_one, fnX, ← map_mul, ← map_mul]
    congr 1
    simp [xPoly, xIter, xNum, xDen]
    rw [show (C (4 : K)) = 4 from rfl]; ring

end OneCurve

end NistP.LowerBound

namespace NistP.Curve

open NistP.LowerBound MvPolynomial

variable (C : Curve)

/-- STATUS: For programs that are right at the points over the prime field only, the bound of two levels a doubling fails
for runs longer than half a scalar: if `bits < 2 k`, some `u / v²` of depth below `2 k` is `x(2ᵏ P)` at all points. -/
theorem exists_depth_lt_two_mul {k : ℕ} (hk : C.bits < 2 * k) : ∃ t < 2 * k, ∃ u v : Fn (-3 : C.F) C.b,
    u ∈ Depth (affineInputs _ _) t ∧ v ∈ Depth (affineInputs _ _) t ∧ v ≠ 0 ∧
    ∀ (P : C.Point) (x y x' y' : C.F) (hP : IsAff P x y), IsAff (2 ^ k • P) x' y' →
      valueAt hP u = x' * valueAt hP v ^ 2 := by
  obtain ⟨u, hu, h⟩ := C.exists_depth_bits (2 ^ k)
  exact ⟨_, hk, u, 1, hu, Depth.mono (Nat.zero_le _) (Submodule.subset_span (by simp) : (1 : Fn _ _) ∈ affineInputs _ _),
    one_ne_zero, fun P x y x' y' hP h' => by simp [h P x y x' y' hP h']⟩

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- A program whose `Z'` is zero does not double. -/
theorem not_doublesOn_zero (pX pN pL : B C.F) : ¬DoublesOn (-3 : C.F) C.b pX pN pL 0 := fun h => by
  obtain ⟨-, _, _, -, -, -, h⟩ := h
  simp at h

/-- The program that returns its input does not double. -/
theorem not_doublesOn_id : ¬DoublesOn (-3 : C.F) C.b x n l z := fun h => by
  have := C.isLeast_seven_products.2 ⟨x, n, l, z, ⟨_, .base, by simp [X_mem_inputs]⟩, h⟩
  omega

/-- STATUS: With the wrong sign of `Z'`, which gives minus the double, the targets do not meet `DoublesOn`. -/
theorem not_doublesOn_neg : ¬DoublesOn (-3 : C.F) C.b (dblX x n l) (dblN x n l) (dblL x n l) (n * z) := by
  rintro ⟨h, P, v, hP, hl, hnz, hz⟩
  obtain ⟨⟨a, b, ⟨h1, e1⟩, -, eN⟩, -⟩ := h P v hP hl hnz hz
  obtain ⟨⟨a', b', ⟨h2, e2⟩, -, eN'⟩, -⟩ := double_over C.two_ne_zero hP hl hnz
  rw [e1] at e2
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using e2
  have eN : dblN (v 0) (v 1) (v 2) = 2 * b * (v 1 * v 3) ^ 3 := by simpa [dblN] using eN
  have hb : b = 0 := by
    have : 2 * 2 * b * (v 1 * v 3) ^ 3 = 0 := by linear_combination eN' - eN
    simpa [C.two_ne_zero, left_ne_zero_of_mul hnz, right_ne_zero_of_mul hnz] using this
  have := IsAff.eqn (P := P + P) ⟨h1, e1⟩
  exact C.cubic_no_root a (by rw [← this, hb]; simp)

end NistP.Curve
