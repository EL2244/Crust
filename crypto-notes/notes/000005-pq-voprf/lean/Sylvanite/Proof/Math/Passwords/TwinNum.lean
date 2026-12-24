import Sylvanite.Spec.Passwords.Numbers
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Passwords.ToolsDraw2
import Sylvanite.Proof.Math.Passwords.LawsInst
/-! `twinErr` in the ROM is at most `romTwin`. -/
open ENNReal
namespace Sylvanite.Pw
open Quantum

theorem twin_rom {g T τ : ℕ} (h : T + 2 ≤ τ) : twinErr Loss.rom g T ≤ romTwin g τ := by
  have a : (T : ℝ≥0∞) + 2 ≤ τ := by exact_mod_cast h
  refine rt_le_of_le_sq (y := rt g * τ / 2 ^ num(digestBits / 2)) ?_
  calc _ ≤ g * (τ ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞) := by simp only [Loss.rom]; gcongr
    _ = _ := by
      rw [div_eq_mul_inv (_ * _), mul_pow, mul_pow, rt_sq, ← ENNReal.inv_pow, ← pow_mul, div_eq_mul_inv]
      ring

end Sylvanite.Pw
