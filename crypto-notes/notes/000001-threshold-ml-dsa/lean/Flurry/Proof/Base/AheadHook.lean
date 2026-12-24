import Flurry.Proof.Base.BaseOra
import Common.MLDSA
import Common.Tools.Ring
import Common.Basic

/-! # The image of a hint -/

noncomputable section
open Common
namespace Flurry
namespace Ahead
open Classical Finset Function
open scoped ENNReal

variable (A : Mat)

theorem modq_add {n : ℕ} (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by
  funext i; simp [modq]

theorem image_hint (hR : RingFacts) (c : Fin 256 → ℤ) (s r : Pair) :
    image A (scale c s.1 + r.1, scale c s.2 + r.2) - scale c (image A s) = image A r := by
  obtain ⟨h1, h2, -, h4, -⟩ := hR
  simp only [image, modq_add, app_add, h1, h2, h4]; abel

end Ahead
end Flurry
