import MoulinTracked.Proof.Lines35.Quad

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.High

variable {n : Fin H → Finset (Fin 93) → ℝ} {w L : ℝ} {Φ : ℕ → ℝ}

theorem gen_B (hL : LineBoundW (DeltaW n) w (11 / 25) 95 Φ)
    (hG : genW n w = avg fun ζ : Point → Bool => ∏ l, (1 + w * DeltaW n l fun k => ζ (point l k)))
    (h : 13272 / 475 + (407345 * Φ 0 + 0 * Φ 1 + 268495 * Φ 2) / 95 ≤ L) : genW n w ≤ Real.exp L :=
  (gen_le (q := 1106 / 25) (by norm_num) (by convert quad_B using 1; norm_num) hL hG).trans
    (Real.exp_le_exp.2 (by push_cast; linarith))

end MoulinTracked.Proof.Lines35.Quad
