import Graupel.Proof.RowsLimbs
import Graupel.Statement.Circuit.NoiseBounds
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Graupel.Proof.Noise Graupel.Proof.Rows

theorem tp_square : Rows.tp ^ 2 + 7 * Rows.tp = 769 := by
  have sum : Rows.tp + five tpBar = -7 := by
    rw [Rows.tp, five_eq, five_eq]
    simp only [tp, tpBar, Matrix.cons_val]
    push_cast; linear_combination 7 * phi5
  linear_combination Rows.tp * sum - tp_bar
theorem tp_root (σ : Emb) : σ Rows.tp ^ 2 + 7 * σ Rows.tp = 769 := by
  simpa only [map_add, map_mul, map_pow, map_ofNat] using congrArg σ tp_square
theorem tp_le (σ : Emb) : ‖σ Rows.tp‖ ≤ 31.46 := by
  have := norm_sub_le (769 : ℂ) (7 * σ Rows.tp)
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, ← tp_root σ, add_sub_cancel_right, norm_pow] at this
  nlinarith [norm_nonneg (σ Rows.tp)]
theorem le_tp (σ : Emb) : 24 ≤ ‖σ Rows.tp‖ := by
  have := norm_add_le (σ Rows.tp ^ 2) (7 * σ Rows.tp)
  rw [tp_root σ, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow] at this
  nlinarith [norm_nonneg (σ Rows.tp)]

def Sized (k : Claim) (A B E : ℝ) : Prop := ∀ σ : Emb, ‖k.a σ‖ ≤ A * ‖σ Rows.tp‖ ^ 4 ∧ ‖k.b σ‖ ≤ B * ‖σ Rows.tp‖ ^ 4 ∧ k.g σ = 0 ∧
  0 ≤ k.e σ ∧ k.e σ ≤ E * ‖σ Rows.tp‖ ^ 4 ∧ k.f2 σ = 0
end Graupel.Proof.Passes
