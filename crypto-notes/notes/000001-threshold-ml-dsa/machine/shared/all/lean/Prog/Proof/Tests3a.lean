import Lang.Logic
import Lang.ArraysNum
import Calls.Range
import Prog.Code.Tests
/-! Challenges as bytes: the loops of narrow and widen. -/
namespace Threshold.Pf
open Threshold.Lang Threshold.Code Threshold.Num
variable (O : Oracle)

theorem gr_narrow (d c : Vec) (f : Nat → Int) (hd : d.size = 256) (hc : Is c 256 fun k => (f k % 8380417).toNat)
    (hf : ∀ k, k < 256 → (f k).natAbs ≤ 1) : narrow.Does O [] [d, c] fun _ out => Is (out 0) 256 fun k => enc 256 (f k) := by
  have sz := hc.1
  vc_start
  vc_for ∀ j, j < k → rd d j = enc 256 (f j)
  · intro j hj; omega
  · have e : rd c k = (f k % 8380417).toNat := hc.2 k hi_k
    have e1 := hf k hi_k
    have e2 : rd c k = 0 ∨ rd c k = 1 ∨ rd c k = 8380416 := by omega
    vc
    intro j hj; rw [rd_wr]; split
    · rename_i h; rw [h.1]; unfold enc; omega
    · apply inv; omega
  · vc; exact ⟨sz_d, inv⟩
theorem gr_widen (c d : Vec) (f : Nat → Int) (hc : c.size = 256) (hd : Is d 256 fun k => enc 256 (f k))
    (hf : ∀ k, k < 256 → (f k).natAbs ≤ 1) : widen.Does O [] [c, d] fun _ out => Is (out 0) 256 fun k => (f k % 8380417).toNat := by
  have sz := hd.1
  vc_start
  vc_for ∀ j, j < k → rd c j = (f j % 8380417).toNat
  · intro j hj; omega
  · have e : rd d k = enc 256 (f k) := hd.2 k hi_k
    have e1 := hf k hi_k
    unfold enc at e
    have e2 : rd d k = 0 ∨ rd d k = 1 ∨ rd d k = 255 := by omega
    vc
    intro j hj; rw [rd_wr]; split
    · rename_i h; rw [h.1]; omega
    · apply inv; omega
  · vc; exact ⟨sz_c, inv⟩
end Threshold.Pf
