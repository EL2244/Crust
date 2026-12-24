import Pingo.Robust.Statement.Figures
import Pingo.Bound.Proof.Sums
/-! # Robust Pingo: the additive terms -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Robust.Proof
open Real
open Glaze.Proof (bits_pos bits_lit)
open Pingo.Bound.Proof

namespace Figures
lemma q_cast : ((Common.q : ℕ) : ℝ) = 8380417 := by norm_num [Common.q]
lemma prime_cast : ((prime : ℕ) : ℝ) = 2 ^ 255 - 19 := by norm_num [prime]
lemma up_166_5 : bits 166.5 ≤ 0.7072 / 2 ^ 166 := bits_up 166 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma low_166_5 : 0.7071 / 2 ^ 166 ≤ bits 166.5 := bits_low 166 2 1 (by norm_num) (by norm_num) (by norm_num)
lemma low_89_6 : 0.6597 / 2 ^ 89 ≤ bits 89.6 := bits_low 89 5 3 (by norm_num) (by norm_num) (by norm_num)
lemma low_250_3 : 0.8122 / 2 ^ 250 ≤ bits 250.3 := bits_low 250 10 3 (by norm_num) (by norm_num) (by norm_num)
end Figures
open Figures

theorem added : Added := by
  refine ⟨?_, le_trans ?_ low_166_5, ?_⟩ <;> simp only [bits, bits_num, q_cast, prime_cast] <;> norm_num

theorem free : Free := by
  intro t k c hQ hN e hk
  have r := realCaps c
  have base := (smallTerms t.toTerms k c (e ▸ hN) hk).1
  have a := free_le c (k := k) (e ▸ hN)
  have h0 : (0 : ℝ) ≤ t.Qh := t.Qh.cast_nonneg
  have b := mul_le_mul_of_nonneg_left (perCall_le c) h0
  have d := mul_le_mul_of_nonneg_left low_250_3 h0
  have n : (t.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have s : (t.Qt : ℝ) ≤ 2 ^ 76 := by exact_mod_cast hQ
  have u := mul_le_mul (mul_le_mul r.Qa r.T t.T.cast_nonneg (by norm_num)) up_166_5 (bits_pos _).le (by norm_num)
  rw [Terms.run, Terms.chk]
  simp only [bits, bits_lit 254, bits_lit 130, bits_lit 181, bits_lit 253] at *
  linarith [low_89_6]

end Pingo.Robust.Proof
