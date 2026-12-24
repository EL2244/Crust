import NistP.Formulas.Doubling.PlaneEntry6m5s
import NistP.Formulas.Doubling.PlaneDbl4m4s
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

/-!
# The slope plane and division polynomials

The state that `plane-entry-6m5s` makes from an affine point consists of values of division
polynomials, that is, of the elliptic divisibility sequence `ψₙ` of the point (Ward, Amer. J. Math. 70,
1948): `s = ψ₃³`, `t = (ψ₄ / ψ₂)²`, `e + t = ψ₅`. One doubling on the plane replaces the sequence `ψₙ` by
`ψ₂ₙ / ψ₂`, which is the sequence of `2 P` up to scale (Halphen, Traité des fonctions elliptiques I, 1886,
pp. 105-106), read at the same places. This is not the doubling step
of Shipsey's thesis or of Stange (ePrint 2006/392), which moves a block of consecutive terms from `k` to `2 k`
within one sequence. Mathlib's `preΨ' n` is `ψₙ` for odd `n` and `ψₙ / ψ₂` for even `n`, where `ψ₂ = 2 y`.
-/
namespace NistP.Formulas

open WeierstrassCurve Polynomial

variable {R : Type*} [CommRing R] {a b x y e t s eta D : R}

/-- STATUS: For `y² = x³ + a x + b` the entry gives `s = ψ₃³`, `t = (ψ₄ / ψ₂)²`, `eta = ψ₄`,
`e + t = ψ₅`, `ψ₃ e = ψ₆ / ψ₂`, `s e - t (e + t) = ψ₇` and `(ψ₄ / ψ₂) F = ψ₈ / ψ₂` for
`F = s e - (e + t)²`, over any commutative ring. -/
theorem plane_entry_division (h : y ^ 2 = x ^ 3 + a * x + b)
    (ε : plane_entry_6m5s.prog.eval [x, 2 * y, 1, 3 * x ^ 2 + a] = [e, t, s, eta, D]) :
    let ψ : ℕ → R := fun n => ((short a b).preΨ' n).eval x
    D = ψ 3 ∧ s = ψ 3 ^ 3 ∧ t = ψ 4 ^ 2 ∧ eta = 2 * y * ψ 4 ∧ e + t = ψ 5 ∧ ψ 3 * e = ψ 6 ∧
      s * e - t * (e + t) = ψ 7 ∧ ψ 4 * (s * e - (e + t) ^ 2) = ψ 8 := by
  intro ψ
  refine plane_entry_6m5s.lines ε fun g m n hg hD hm hn ht hs he heta => ?_
  obtain rfl : b = y ^ 2 - x ^ 3 - a * x := by linear_combination -h
  have h2 : (short a (y ^ 2 - x ^ 3 - a * x)).Ψ₂Sq.eval x = g := by
    simp [Ψ₂Sq, short, b₂, b₄, b₆, hg]; ring
  have h3 : ψ 3 = D := by
    simp [ψ, Ψ₃, short, b₂, b₄, b₆, b₈, hD, hg]; ring
  have h4 : ψ 4 = n := by
    simp [ψ, preΨ₄, short, b₂, b₄, b₆, b₈, hn, hm, hD, hg]; ring
  have h5 : ψ 5 = ψ 4 * g ^ 2 - ψ 3 ^ 3 := by
    simp only [ψ, ← h2]
    simpa using congrArg (eval x) (preΨ'_odd (short a (y ^ 2 - x ^ 3 - a * x)) 0)
  have h6 : ψ 6 = ψ 3 * ψ 5 - ψ 3 * ψ 4 ^ 2 := by
    simp only [ψ]
    simpa using congrArg (eval x) (preΨ'_even (short a (y ^ 2 - x ^ 3 - a * x)) 0)
  have h7 : ψ 7 = ψ 5 * ψ 3 ^ 3 - ψ 4 ^ 3 * g ^ 2 := by
    simp only [ψ, ← h2]
    simpa using congrArg (eval x) (preΨ'_odd (short a (y ^ 2 - x ^ 3 - a * x)) 1)
  have h8 : ψ 8 = ψ 3 ^ 2 * ψ 4 * ψ 6 - ψ 4 * ψ 5 ^ 2 := by
    simp only [ψ]
    simpa using congrArg (eval x) (preΨ'_even (short a (y ^ 2 - x ^ 3 - a * x)) 1)
  have hm' : 2 * m = n + g ^ 2 := by rw [hn]; ring
  rw [h8, h7, h6, h5, h4, h3, he, hm', hs, ht, heta]
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- STATUS: One doubling on the slope plane after the entry gives `s' = (ψ₆ / ψ₂)³`, `t' = F²` for
`(ψ₄ / ψ₂) F = ψ₈ / ψ₂`, `e' + t' = ψ₁₀ / ψ₂` and `eta' = ψ₈`, over any commutative ring. -/
theorem plane_step_division {e' t' s' eta' F : R} (h : y ^ 2 = x ^ 3 + a * x + b)
    (ε : plane_entry_6m5s.prog.eval [x, 2 * y, 1, 3 * x ^ 2 + a] = [e, t, s, eta, D])
    (ε' : plane_dbl_4m4s.prog.eval [e, t, s, eta] = [e', t', s', eta', F]) :
    let ψ : ℕ → R := fun n => ((short a b).preΨ' n).eval x
    s' = ψ 6 ^ 3 ∧ t' = F ^ 2 ∧ ψ 4 * F = ψ 8 ∧ e' + t' = ψ 10 ∧ eta' = 2 * y * ψ 8 := by
  intro ψ
  obtain ⟨-, hs, ht, heta, h5, h6, h7, h8⟩ := plane_entry_division h ε
  have h10 : ψ 10 = ψ 4 ^ 2 * ψ 5 * ψ 7 - ψ 3 * ψ 5 * ψ 6 ^ 2 := by
    simp only [ψ]
    simpa using congrArg (eval x) (preΨ'_even (short a b) 2)
  refine plane_dbl_4m4s.lines ε' fun G u tt ee H hG hu htt hee hF ht' hH hs' heta' he' => ?_
  change s = ψ 3 ^ 3 at hs
  change t = ψ 4 ^ 2 at ht
  change eta = 2 * y * ψ 4 at heta
  change e + t = ψ 5 at h5
  change ψ 3 * e = ψ 6 at h6
  change s * e - t * (e + t) = ψ 7 at h7
  change ψ 4 * (s * e - (e + t) ^ 2) = ψ 8 at h8
  rw [← hG, ← hu, ← hF] at h8
  refine ⟨?_, ht', h8, ?_, ?_⟩
  · rw [hs', hee, hG, hs, ← h6]; ring
  · rw [h10, ← ht, ← h5, ← h6, ← h7, he', hs', hH, hF, hee, htt, hu, hG, hs]; ring
  · rw [heta', heta, ← h8]; ring

end NistP.Formulas
