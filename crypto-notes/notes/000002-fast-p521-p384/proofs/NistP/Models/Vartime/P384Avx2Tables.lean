import NistP.Models.Vartime.P384Avx2Half
import NistP.Models.Vartime.Entries

/-! # P-384 on four lanes of doubles, variable time: the stored tables of `G` -/
namespace NistP.Models.Vartime.P384Avx2
open NistP.Word

asm_words mul2Words "tables/P384Avx2.S" "mul2"

theorem mul2_integers : mul2Words.all isInteger = true := by decide +kernel

theorem mul2_check : areCombs params384 plain (params384.gx, params384.gy)
    ((List.range 2).map fun h => tableOf (lowG h 0) (topG h 0)) (doubleTables mul2Words 2) = true := by decide +kernel

/-- STATUS: P-384 on four lanes of doubles, variable time: with the stored tables, the model gives
`Z = 0` or Jacobian coordinates of `[a] G + [b] P`, for every `P = (x, y)` of the curve and all `a, b < n`. -/
theorem coreMul2_shipped {P : P384.Point} {x y : P384.F} (hP : IsAff P x y) {a b : ℕ} (ha : a < P384.n)
    (hb : b < P384.n) : ∃ X Y Z, coreMul2 (entryAt (doubleTables mul2Words 2)) a b x y = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) := by
  refine coreMul2_correct hP (fun h hh i hi => ?_) ha hb
  have := holds_of_areCombs P384.G_isAff mul2_check h hh i
  interval_cases h <;> exact this hi

asm_words halfWords "tables/P384Avx2.S" "half"

theorem half_integers : halfWords.all isInteger = true := by decide +kernel

theorem half_check : areCombs params384 plain (params384.gx, params384.gy)
    ((List.range 2).map fun h => tableOf (Half.lowG h 0) (Half.topG h 0)) (doubleTables halfWords 2) = true := by
  decide +kernel

/-- STATUS: The same for `±[k₀] P₀ ± [k₁] P₁ + [w] G` with odd `k₀, k₁ < 2 ^ 192` and `w < 2 ^ 384`. -/
theorem coreHalf_shipped {P : ℕ → P384.Point} {p : ℕ → P384.F × P384.F} {third : P384.F} (h3 : 3 * third = 1)
    (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2) {k : ℕ → ℕ} (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192)
    (minus : ℕ → Bool) {w : ℕ} (hw : w < 2 ^ 384) :
    ∃ X Y Z, Half.coreHalf p third (entryAt (doubleTables halfWords 2)) k minus w = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  refine Half.coreHalf_correct h3 hP (fun h hh i hi => ?_) hk minus hw
  have := holds_of_areCombs P384.G_isAff half_check h hh i
  interval_cases h <;> exact this hi

end NistP.Models.Vartime.P384Avx2
