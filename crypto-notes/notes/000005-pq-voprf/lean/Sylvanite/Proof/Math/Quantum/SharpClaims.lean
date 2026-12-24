import Sylvanite.Proof.Math.Quantum.SharpPrf
import Sylvanite.Proof.Math.Quantum.CalmKit
import Sylvanite.Proof.Math.Quantum.SharpVictim
/-! The term `extracting` is at least one for large counts. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf
open Quantum hiding hon

theorem one_le_extracting (s : ℕ) {n : ℕ} (hn : ¬ n ≤ 2 ^ num(digestBits)) : 1 ≤ extracting s n := by
  have h : (2 : ℝ≥0∞) ^ num(digestBits / 2 - 7) ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right two_pos (by norm_num)).trans (not_le.1 hn).le
  refine le_add_left ?_
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  refine h.trans (le_mul_of_one_le_right' ?_)
  rw [← rt_of_sq 1, one_pow]
  exact rt_mono ((one_le_pow₀ one_le_two).trans h)

end Sylvanite.Final
