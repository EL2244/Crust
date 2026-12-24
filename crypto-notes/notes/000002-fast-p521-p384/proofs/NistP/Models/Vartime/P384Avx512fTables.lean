import NistP.Models.Vartime.P384Avx512fHalf
import NistP.Models.Vartime.Entries

/-! # P-384 in eight lanes of doubles, variable time: the stored tables of `G / 2` -/
namespace NistP.Models.P384Avx512f
open NistP.Word NistP.Models.Vartime

asm_words sumsWords "tables/P384Avx512f.S" "sums"

theorem sums_integers : sumsWords.all isInteger = true := by decide +kernel

theorem sums_check : areCombs params384 plain halfG ((List.range 4).map fun q => tableOf (lowG q 0) (topG q 0))
    (doubleTables sumsWords 4) = true := by decide +kernel

/-- STATUS: P-384 on eight lanes of doubles, variable time: with the stored tables, the model gives
`Z = 0` or Jacobian coordinates of `[a] G + [b] P`, for every `P = (x, y)` of the curve and all `a, b < n`. -/
theorem coreMul2_shipped {P : P384.Point} {half x y : P384.F} (hh : 2 * half = 1) (hP : IsAff P x y) {a b : ℕ}
    (ha : a < P384.n) (hb : b < P384.n) :
    ∃ X Y Z, coreMul2 half (entryAt (doubleTables sumsWords 4)) a b x y = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) := by
  obtain ⟨H, hH, h2⟩ := exists_halfG
  refine coreMul2_correct hh hP h2 (fun q hq i hi => ?_) ha hb
  have := holds_of_areCombs hH sums_check q hq i
  interval_cases q <;> exact this hi

asm_words oddWords "tables/P384Avx512f.S" "odd"

theorem odd_integers : oddWords.all isInteger = true := by decide +kernel

theorem odd_check : areCombs params384 plain halfG ((List.range 2).map fun h => tableOf (Half.lowG h 0) (Half.topG h 0))
    (doubleTables oddWords 2) = true := by decide +kernel

/-- STATUS: The same for `±[k₀] P₀ ± [k₁] P₁ + [w] G` with odd `k₀, k₁ < 2 ^ 192` and all `w` whose signs fit 384 bits. -/
theorem coreHalf_shipped {P : ℕ → P384.Point} {p : ℕ → P384.F × P384.F} {half : P384.F} (hh : 2 * half = 1)
    (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2) {k : ℕ → ℕ} (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192)
    (minus : ℕ → Bool) {w : ℕ} (hw : halfSigns w < 2 ^ 384) :
    ∃ X Y Z, Half.coreHalf half (entryAt (doubleTables oddWords 2)) k minus w p = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  obtain ⟨H, hH, h2⟩ := exists_halfG
  refine Half.coreHalf_correct hh hP h2 (fun h hh i hi => ?_) hk minus hw
  have := holds_of_areCombs hH odd_check h hh i
  interval_cases h <;> exact this hi

end NistP.Models.P384Avx512f
