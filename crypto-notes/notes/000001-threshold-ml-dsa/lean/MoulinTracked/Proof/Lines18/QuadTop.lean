import MoulinTracked.Proof.Lines18.Quad

namespace MoulinTracked.Proof.Lines18.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines18.High

variable {n : Fin H → Finset (Fin 97) → ℝ} {w L : ℝ} {Φ : ℕ → ℝ}

theorem gen_A (hL : LineBoundW (DeltaW n) w (49 / 50) 32 Φ)
    (hG : genW n w = avg fun ζ : Point → Bool => ∏ l, (1 + w * DeltaW n l fun k => ζ (point l k)))
    (h : 4179 / 20 + (422512 * Φ 0 + 23385 * Φ 1 + 224503 * Φ 2) / 32 ≤ L) : genW n w ≤ Real.exp L :=
  (gen_le (q := 2388 / 5) (by norm_num) (by convert quad_A using 1; norm_num) hL hG).trans
    (Real.exp_le_exp.2 (by push_cast; linarith))

theorem gen_B (hL : LineBoundW (DeltaW n) w (3 / 5) 72 Φ)
    (hG : genW n w = avg fun ζ : Point → Bool => ∏ l, (1 + w * DeltaW n l fun k => ζ (point l k)))
    (h : 8769 / 200 + (422512 * Φ 0 + 23385 * Φ 1 + 224503 * Φ 2) / 72 ≤ L) : genW n w ≤ Real.exp L :=
  (gen_le (q := 2923 / 50) (by norm_num) (by convert quad_B using 1; norm_num) hL hG).trans
    (Real.exp_le_exp.2 (by push_cast; linarith))

end MoulinTracked.Proof.Lines18.Quad
