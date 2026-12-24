import NistP.Edge.Text.Shake
import NistP.Edge.Sponge.Pieces
/-! # The rounds in shake256_lanes, 8 lanes -/
namespace NistP.Edge.Shake
open Words
set_option Elab.async false

theorem shape8 : Text.shake8.shake256_lanes =
    ⟨4, 518, many 8 64 64 1600 514 516 (looped 14 (inner Text.shake8.shake256_lanes.body))⟩ := by rfl

def Turn8 (k : Nat) : Prop := turn 8 518 0 4 14 [0, 1, 2, 3, 5, 6, 9] (inner Text.shake8.shake256_lanes.body) k = true

theorem turn8_0 : Turn8 0 := by unfold Turn8; decide +kernel
theorem turn8_1 : Turn8 1 := by unfold Turn8; decide +kernel
theorem turn8_2 : Turn8 2 := by unfold Turn8; decide +kernel
theorem turn8_3 : Turn8 3 := by unfold Turn8; decide +kernel
theorem turn8_4 : Turn8 4 := by unfold Turn8; decide +kernel
theorem turn8_5 : Turn8 5 := by unfold Turn8; decide +kernel
theorem turn8_6 : Turn8 6 := by unfold Turn8; decide +kernel
theorem turn8_7 : Turn8 7 := by unfold Turn8; decide +kernel
theorem turn8_8 : Turn8 8 := by unfold Turn8; decide +kernel
theorem turn8_9 : Turn8 9 := by unfold Turn8; decide +kernel
theorem turn8_10 : Turn8 10 := by unfold Turn8; decide +kernel
theorem turn8_11 : Turn8 11 := by unfold Turn8; decide +kernel

theorem turns8 : ∀ k, k < 12 → Turn8 k
  | 0, _ => turn8_0
  | 1, _ => turn8_1
  | 2, _ => turn8_2
  | 3, _ => turn8_3
  | 4, _ => turn8_4
  | 5, _ => turn8_5
  | 6, _ => turn8_6
  | 7, _ => turn8_7
  | 8, _ => turn8_8
  | 9, _ => turn8_9
  | 10, _ => turn8_10
  | 11, _ => turn8_11
  | _ + 12, h => absurd h (by omega)

end NistP.Edge.Shake
