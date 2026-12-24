import MoulinTracked.Proof.Lines35.LibPaley
import MoulinTracked.Proof.Lines35.SpecLog
import MoulinTracked.Proof.Lines35.SpecTable

open MeasureTheory Finset

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

lemma moment_const (p : ℕ) (G : (Fin H → ℝ) → ℝ) : moment p (fun _ => G) = ∫ y, G y ^ p ∂(γ (Fin H)) := by
  simp only [moment, ← sum_mul, law.sum_u, one_mul]

def above (p : ℕ × ℕ) (e : ℕ) : Prop := 2 ^ (1000 * p.2) < p.1 ^ 1000 * 2 ^ e

instance (p : ℕ × ℕ) (e : ℕ) : Decidable (above p e) := by unfold above; infer_instance

lemma NormLe.lt {G : Fn} {p e : ℕ} (h : NormLe G p e) (hp : p ≠ 0) {v : ℕ × ℕ} (hv : above v e) : NormLt G p (val v) := by
  refine h.trans_lt (pow_lt_pow_left₀ ?_ (by positivity) hp)
  refine lt_of_pow_lt_pow_left₀ 1000 (by unfold val; positivity) ?_
  have h1 : ((2 : ℝ) ^ (-(e : ℝ) / 1000)) ^ 1000 = ((2 : ℝ) ^ e)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1; push_cast; ring
  have h2 : (2 : ℝ) ^ (1000 * v.2) < (v.1 : ℝ) ^ 1000 * 2 ^ e := by exact_mod_cast hv
  rw [h1, val]
  push_cast
  rw [div_pow, ← pow_mul, mul_comm v.2, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h2

end MoulinTracked.Proof.Lines35
