import Frm.ConInst
import Frm.ConRevAlg
namespace Frm.Con.Bad
open Lean.Grind Frm.Lss
open Frm.Mod (smul)
variable {K X : Type} [CommRing K] [Mod K X]

def lc (d e w : X) (a b c : K) : X := smul a d + smul b e + smul c w
theorem lc_add (d e w : X) (a b c a' b' c' : K) : lc d e w a b c + lc d e w a' b' c' = lc d e w (a + a') (b + b') (c + c') := by
  unfold lc; rw [add4 (K := K), add4 (K := K) (smul a d), Mod.add_smul, Mod.add_smul, Mod.add_smul]
theorem lc_smul (d e w : X) (r a b c : K) : smul r (lc d e w a b c) = lc d e w (r * a) (r * b) (r * c) := by
  unfold lc; rw [Mod.smul_add, Mod.smul_add, Mod.mul_smul, Mod.mul_smul, Mod.mul_smul]
theorem lc_last (d e w : X) : lc d e w (0 : K) 0 1 = w := by
  unfold lc; rw [Mod.zero_smul, Mod.zero_smul, Mod.one_smul, Mod.zero_add (K := K), Mod.zero_add (K := K)]
theorem lc_row (d e w : X) (ρ c : K) : d + smul ρ e + smul c w = lc d e w 1 ρ c := by unfold lc; rw [Mod.one_smul]

/-- **Two answers on one nonce** give the weighted share w, if δ inverts the difference of the challenges. -/
theorem two_answers (k w : X) {c c' δ : K} (h : δ * (c - c') = 1) :
    smul δ (k + smul c w + smul (-1 : K) (k + smul c' w)) = w := by
  have r : ∀ c : K, k + smul c w = lc k k w 1 0 c := fun c => by
    rw [← lc_row, Mod.zero_smul, madd_zero (K := K)]
  rw [r, r, lc_smul, lc_add, lc_smul, show δ * (1 + -1 * 1) = 0 by grind, show δ * (0 + -1 * 0) = 0 by grind,
    show δ * (c + -1 * c') = 1 by grind, lc_last]

/-- The determinant of the rows (1, ρ, c). -/
def det3 (ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ : K) : K := (ρ₂ - ρ₁) * (c₃ - c₁) - (ρ₃ - ρ₁) * (c₂ - c₁)
def solve3 (δ ρ₁ ρ₂ ρ₃ : K) (z₁ z₂ z₃ : X) : X := smul δ (smul (ρ₃ - ρ₂) z₁ + smul (ρ₁ - ρ₃) z₂ + smul (ρ₂ - ρ₁) z₃)
/-- **Three answers on two nonces** give the weighted share w, if δ inverts the determinant. -/
theorem three_answers (d e w : X) {ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ δ : K} (h : δ * det3 ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ = 1) :
    solve3 δ ρ₁ ρ₂ ρ₃ (d + smul ρ₁ e + smul c₁ w) (d + smul ρ₂ e + smul c₂ w) (d + smul ρ₃ e + smul c₃ w) = w := by
  unfold det3 at h
  simp only [solve3, lc_row, lc_smul, lc_add]
  rw [show δ * ((ρ₃ - ρ₂) * 1 + (ρ₁ - ρ₃) * 1 + (ρ₂ - ρ₁) * 1) = 0 by grind,
    show δ * ((ρ₃ - ρ₂) * ρ₁ + (ρ₁ - ρ₃) * ρ₂ + (ρ₂ - ρ₁) * ρ₃) = 0 by grind,
    show δ * ((ρ₃ - ρ₂) * c₁ + (ρ₁ - ρ₃) * c₂ + (ρ₂ - ρ₁) * c₃) = 1 by grind, lc_last]

end Frm.Con.Bad
