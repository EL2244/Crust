import Lang.KeccakProofA
import Lang.KeccakProofB
import Lang.Logic
/-! The procedures without loops. -/
namespace Threshold.Lang.Kp
open Threshold.Keccak hiding rotl
variable {O : Oracle} {a e : Vec}

theorem all25 (h : a.size = 25) : [rd a 0, rd a 1, rd a 2, rd a 3, rd a 4, rd a 5, rd a 6, rd a 7, rd a 8, rd a 9, rd a 10, rd a 11, rd a 12, rd a 13,
    rd a 14, rd a 15, rd a 16, rd a 17, rd a 18, rd a 19, rd a 20, rd a 21, rd a 22, rd a 23, rd a 24].toArray = a :=
  (congrArg List.toArray (toList_eq_map h)).symm

theorem sponge_xor.spec {p b : Nat} (ha : a.size = 25) (hp : p < 200) :
    sponge_xor.Does O [p, b] [a] fun _ out => out 0 = xorByte a p b := by
  vc_start
  have := shift_fits p b
  vc
  exact (xorByte_eq ..).symm

theorem store_lane.spec {v : Nat} (he : e.size = 8) :
    store_lane.Does O [v] [e] fun _ out => ∀ j, j < 8 → rd (out 0) j = v / 2 ^ (8 * j) % 256 := by
  vc_start
  vc
  intro j hj
  rw [wr8 he, rd_toArray]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Threshold.Lang.Kp
