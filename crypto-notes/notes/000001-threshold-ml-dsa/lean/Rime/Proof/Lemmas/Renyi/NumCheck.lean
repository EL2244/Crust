import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace Rime.Lemmas.RenyiNumbers

def rup (x : ℚ) : ℚ := (⌈x * 2 ^ 40⌉ : ℤ) / 2 ^ 40
def rdn (x : ℚ) : ℚ := (⌊x * 2 ^ 40⌋ : ℤ) / 2 ^ 40

theorem le_rup (x : ℚ) : x ≤ rup x := by
  unfold rup; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
theorem rdn_le (x : ℚ) : rdn x ≤ x := by
  unfold rdn; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

theorem affine_le {p q r s X X1 X2 : ℝ} (h1 : p + q * X1 ≤ r + s * X1) (h2 : p + q * X2 ≤ r + s * X2)
    (a : X1 ≤ X) (b : X ≤ X2) : p + q * X ≤ r + s * X := by
  rcases le_total q s with h | h
  · nlinarith
  · nlinarith

end Rime.Lemmas.RenyiNumbers
