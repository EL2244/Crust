import NistP.Edge.Text.Shake
import NistP.Edge.Sponge.Pieces
/-! # The rounds in shake256_lanes, 4 lanes -/
namespace NistP.Edge.Shake
open Words
set_option Elab.async false

theorem shape4 : Text.shake4.shake256_lanes =
    ⟨4, 270, many 4 32 32 800 266 268 (looped 14 (inner Text.shake4.shake256_lanes.body))⟩ := by rfl

def Turn4 (k : Nat) : Prop := turn 4 270 0 4 14 [0, 1, 2, 3, 5, 6, 9] (inner Text.shake4.shake256_lanes.body) k = true

theorem turn4_0 : Turn4 0 := by unfold Turn4; decide +kernel
theorem turn4_1 : Turn4 1 := by unfold Turn4; decide +kernel
theorem turn4_2 : Turn4 2 := by unfold Turn4; decide +kernel
theorem turn4_3 : Turn4 3 := by unfold Turn4; decide +kernel
theorem turn4_4 : Turn4 4 := by unfold Turn4; decide +kernel
theorem turn4_5 : Turn4 5 := by unfold Turn4; decide +kernel
theorem turn4_6 : Turn4 6 := by unfold Turn4; decide +kernel
theorem turn4_7 : Turn4 7 := by unfold Turn4; decide +kernel
theorem turn4_8 : Turn4 8 := by unfold Turn4; decide +kernel
theorem turn4_9 : Turn4 9 := by unfold Turn4; decide +kernel
theorem turn4_10 : Turn4 10 := by unfold Turn4; decide +kernel
theorem turn4_11 : Turn4 11 := by unfold Turn4; decide +kernel

theorem turns4 : ∀ k, k < 12 → Turn4 k
  | 0, _ => turn4_0
  | 1, _ => turn4_1
  | 2, _ => turn4_2
  | 3, _ => turn4_3
  | 4, _ => turn4_4
  | 5, _ => turn4_5
  | 6, _ => turn4_6
  | 7, _ => turn4_7
  | 8, _ => turn4_8
  | 9, _ => turn4_9
  | 10, _ => turn4_10
  | 11, _ => turn4_11
  | _ + 12, h => absurd h (by omega)

end NistP.Edge.Shake
