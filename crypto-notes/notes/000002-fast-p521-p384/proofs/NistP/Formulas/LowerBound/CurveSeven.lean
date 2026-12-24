import NistP.Formulas.LowerBound.CurveDescent

/-!
# Seven multiplications are the least on one curve, at scale 1

The model is that of `NistP.Formulas.LowerBound.Programs`. The curve `y² = x³ + a x + b` is fixed, with `a b ≠ 0` and no singular
point, and the program may use its equation and any constants of the field. The inputs are `X = x Z²`, `N = 2 y Z³`,
`L = (3 x² + a) Z⁴` and `Z`, for a general point `(x, y)` and a free `Z`, as in `NistP.Formulas.LowerBound.FixedCurve`.

**The proof.** `N Z` can be taken first. Comparing top parts in `Z`, three products give no combination of the other targets
but `X'`, and after it a fourth gives no combination of `N'` and `L'`.

**Not covered.** Scales that are not constants (see `NistP.Formulas.LowerBound.CurveSevenScales`), `a = 0` or `b = 0` (`six_products_of_b_zero`), `Z = 1`, other or longer states, several doublings together,
division, branches.
-/
namespace NistP.LowerBound

open Polynomial

variable {K : Type*} [Field K] {a b : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
  (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
include h2 h3 ha hb hΔ

local notation "sX" => curveX a b
local notation "sN" => curveN a b
local notation "sL" => curveL a b

/-- STATUS: On one elliptic curve `y² = x³ + a x + b` with `a b ≠ 0`, over any field of characteristic not 2 or 3, seven is
exactly the least number of multiplications of a division-free program that computes `X', N', L', N Z` at scale 1 from
`X, N, L, Z` of a general point with `Z` free. The program may use the equation of the curve and any constants. -/
theorem isLeast_seven_on_curve : IsLeast {k | ∃ W : Submodule K (Fn a b)[X], Reach (curveInputs a b) k W ∧
    dblX sX sN sL ∈ W ∧ dblN sX sN sL ∈ W ∧ dblL sX sN sL ∈ W ∧ sN * X ∈ W} 7 := by
  constructor
  · obtain ⟨W, hW, hm⟩ := (isLeast_seven h2 h3).1
    obtain ⟨V, hV, hm'⟩ := hW.map (onCurve a b).toRingHom id (fun c y => by simp) onCurve_inputs
    exact ⟨V, hV, by simpa [onCurve, dblX, map_ofNat] using hm' _ (hm (dblX (.X 0) (.X 1) (.X 2)) (by simp)),
      by simpa [onCurve, dblN, map_ofNat] using hm' _ (hm (dblN (.X 0) (.X 1) (.X 2)) (by simp)),
      by simpa [onCurve, dblL, dblN, map_ofNat] using hm' _ (hm (dblL (.X 0) (.X 1) (.X 2)) (by simp)),
      by simpa [onCurve] using hm' _ (hm (.X 1 * .X 3) (by simp))⟩
  · rintro k ⟨W, h, hX, hN, hL, hZ⟩
    obtain ⟨eX, eN, eL⟩ := curve_targets (a := a) (b := b)
    exact OnCurve.seven_le_const h2 h3 ha hb hΔ h (eX ▸ hX) (eN ▸ hN) (eL ▸ hL)
      (by rw [curveN, mul_assoc, ← pow_succ] at hZ; exact hZ)

omit h2 h3 ha hb hΔ in
/-- STATUS: The bound fails for `b = 0`, where `N² = 4 X (L - 2 X²)`, if `r² = -2` in the field: six products (and a
multiplication by `r`, free in this model) give `X', N', L', N Z`. -/
theorem six_products_of_b_zero {R : Type*} [CommRing R] [Algebra K R] {r : K} (hr : r ^ 2 = -2) (x n z l : R)
    (hn : n ^ 2 = 4 * x * (l - 2 * x ^ 2)) : ∃ W, Reach (Submodule.span K {1, x, n, l, z}) 6 W ∧
      dblX x n l ∈ W ∧ dblN x n l ∈ W ∧ dblL x n l ∈ W ∧ n * z ∈ W := by
  have old : ∀ {V : Submodule K R} {w v : R}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} := fun h => Submodule.mem_sup_left h
  set V₀ : Submodule K R := Submodule.span K {1, x, n, l, z}
  have hx : x ∈ V₀ := Submodule.subset_span (by simp)
  have hn₀ : n ∈ V₀ := Submodule.subset_span (by simp)
  have hl : l ∈ V₀ := Submodule.subset_span (by simp)
  have hz : z ∈ V₀ := Submodule.subset_span (by simp)
  -- `D = 4 X² - L`, `S = L - 2 X²`, `X' = D²`, `R = 2 S² - X'`, `N' = -2 D R`, `L' = (R + r X') (R - r X')`
  have s₁ := (Reach.base (V₀ := V₀)).step hx hx
  have hD := sub_mem (Submodule.smul_mem _ (4 : K) (new_mem V₀ (x * x))) (old hl)
  have hS := sub_mem (old hl) (Submodule.smul_mem _ (2 : K) (new_mem V₀ (x * x)))
  have s₂ := s₁.step hD hD
  have s₃ := s₂.step (old hS) (old hS)
  have hX := old (w := (l - (2 : K) • (x * x)) * (l - (2 : K) • (x * x)))
    (new_mem (V₀ ⊔ Submodule.span K {x * x}) (((4 : K) • (x * x) - l) * ((4 : K) • (x * x) - l)))
  have hR := sub_mem (Submodule.smul_mem _ (2 : K) (new_mem _ _)) hX
  have s₄ := s₃.step (old (old hD)) hR
  have s₅ := s₄.step (old (add_mem hR (Submodule.smul_mem _ r hX))) (old (sub_mem hR (Submodule.smul_mem _ r hX)))
  have hr' : algebraMap K R r ^ 2 = -2 := by rw [← map_pow, hr, map_neg, map_ofNat]
  refine ⟨_, s₅.step (s₅.base_le hn₀) (s₅.base_le hz), ?_, ?_, ?_, new_mem _ _⟩
  · convert old (old (old hX)) using 1
    simp only [dblX, Algebra.smul_def, map_ofNat, hn]; ring
  · convert old (old (Submodule.smul_mem _ (-2 : K) (new_mem _ _))) using 1
    simp only [dblN, Algebra.smul_def, map_neg, map_ofNat, show n ^ 4 = (n ^ 2) ^ 2 by ring, hn]; ring
  · convert old (new_mem _ _) using 1
    simp only [dblL, dblN, Algebra.smul_def, map_ofNat, show n ^ 4 = (n ^ 2) ^ 2 by ring, hn]
    linear_combination (4 * x ^ 2 - l) ^ 4 * hr'

end NistP.LowerBound
