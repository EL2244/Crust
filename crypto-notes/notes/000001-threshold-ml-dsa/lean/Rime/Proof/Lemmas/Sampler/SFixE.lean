import Rime.Proof.Lemmas.Sampler.Analysis2
import Rime.Proof.Lemmas.Sampler.SFixStmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a) ≤ 1 := by
    have := Real.exp_le_exp.2 (show -a ≤ 0 by linarith); rwa [Real.exp_zero] at this
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; ring_nf
  have h4 : -(b - a) + 1 ≤ Real.exp (-(b - a)) := Real.add_one_le_exp _
  have h0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h3]
  nlinarith [mul_le_mul_of_nonneg_left h4 h0, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hab)]

theorem eErr : EErr := by
  intro w v hv1 hv2 hw g hg
  have hvpos : 0 < v := by linarith
  have h257 : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := by rw [pow_succ]; ring
  have hKbig : (2 : ℝ) ^ 40 ≤ 2 ^ 256 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hw0' : (0 : ℝ) ≤ w := by
    have hwl : (2 : ℝ) ^ 256 / v - 1 ≤ w := by rw [abs_le] at hw; linarith
    have : (1 : ℝ) ≤ 2 ^ 256 / v := by
      rw [le_div_iff₀ hvpos]; nlinarith
    linarith
  have hw0 : 0 ≤ w := by exact_mod_cast hw0'
  have hy2 : (w : ℝ) / 2 ^ 257 ≤ 2 := by
    have hwu : (w : ℝ) ≤ 2 ^ 256 / v + 1 := by rw [abs_le] at hw; linarith
    have h1 : (2 : ℝ) ^ 256 / v ≤ 2 ^ 256 := by
      rw [div_le_iff₀ hvpos]; nlinarith
    have h2 : (1 : ℝ) ≤ 2 ^ 256 := le_trans (by norm_num) hKbig
    rw [div_le_iff₀ (by positivity), h257]
    linarith
  have hq := Analysis.q_bound hw0 hy2
  rw [h257] at hq
  generalize hQ : ((qExp w : ℤ) : ℝ) = Q at hq
  generalize hKd : (2 : ℝ) ^ 256 = K at hq hw hKbig
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hKbig
  set t : ℝ := 1 / (2 * v) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 246 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy : |(w : ℝ) / (2 * K) - t| ≤ 1 / (2 * K) := by
    have e : (w : ℝ) / (2 * K) - t = ((w : ℝ) - K / v) / (2 * K) := by
      rw [ht]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
    exact div_le_div_of_nonneg_right hw (by positivity)
  have hy0 : 0 ≤ (w : ℝ) / (2 * K) := div_nonneg hw0' (by positivity)
  set x : ℝ := Real.exp (-t) with hx
  have hex : |Real.exp (-((w : ℝ) / (2 * K))) - x| ≤ 1 / (2 * K) :=
    (abs_exp_neg_sub_le hy0 ht0).trans hy
  have hq' : |Q - K * x| ≤ 241 + 1 / 2 := by
    have e2 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    calc |Q - K * x| ≤ |Q - K * Real.exp (-((w : ℝ) / (2 * K)))| +
          |K * Real.exp (-((w : ℝ) / (2 * K))) - K * x| := abs_sub_le _ _ _
      _ ≤ 241 + K * (1 / (2 * K)) := by
          gcongr
          rw [← mul_sub, abs_mul, abs_of_pos hK]; gcongr
      _ = 241 + 1 / 2 := by rw [e2]
  have hxl : 1 - t ≤ x := by have := Real.add_one_le_exp (-t); rw [hx]; linarith
  have hxu : x ≤ 1 - t / 2 := by
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h2 : x * Real.exp t = 1 := by rw [hx, ← Real.exp_add]; simp
    have hxp : 0 < x := Real.exp_pos _
    nlinarith
  have hx99 : (0.99 : ℝ) ≤ x := by linarith
  have ht4 : 1 / (4 * 496) ≤ t / 2 := by
    rw [ht, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [abs_le] at hq'
  have hQ0 : 0 ≤ Q := by nlinarith
  have hQ1 : Q ≤ K := by nlinarith
  have hθx : |Q / K - x| ≤ (241 + 1 / 2) / K := by
    have e : Q / K - x = (Q - K * x) / K := by field_simp
    rw [e, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hK.le
  set θ : ℝ := Q / K with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set ε0 : ℝ := (241 + 1 / 2) / K with hε0
  have hε0pos : 0 ≤ ε0 := by positivity
  have hε0s : ε0 ≤ (241 + 1 / 2) / 2 ^ 40 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hKbig
  set N : ℕ := g ^ 2 with hN
  have hN65 : (N : ℝ) ≤ 65025 := by
    have : N ≤ 65025 := by rw [hN]; nlinarith
    exact_mod_cast this
  have hpow : K * |θ ^ N - x ^ N| ≤ 2 ^ 25 * x ^ N := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · rw [hN0]; simp
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have habs := abs_pow_sub_pow_le (a := θ) (b := x) (n := N)
    rw [hM, Nat.add_sub_cancel] at habs
    have hmax : max |θ| |x| ≤ x + ε0 := by
      rw [abs_of_nonneg hθ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      apply max_le _ (by linarith)
      rw [abs_le] at hθx; linarith
    have hmax0 : 0 ≤ max |θ| |x| := le_max_of_le_left (abs_nonneg _)
    have hxp : 0 < x := by linarith
    have hu : (x + ε0) ^ M ≤ 2 * x ^ M := by
      have e : x + ε0 = x * (1 + ε0 / x) := by field_simp
      rw [e, mul_pow]
      have h1 : (1 + ε0 / x) ^ M ≤ Real.exp (ε0 / x) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε0 / x)]) M
      rw [← Real.exp_nat_mul] at h1
      have hM65 : (M : ℝ) ≤ 65025 := by
        have : (M : ℝ) + 1 = N := by rw [hM]; push_cast; ring
        linarith
      have h2 : (M : ℝ) * (ε0 / x) ≤ Real.log 2 := by
        have hl := Real.log_two_gt_d9
        have h3 : ε0 / x ≤ ε0 / 0.99 := div_le_div_of_nonneg_left hε0pos (by norm_num) hx99
        have h4 : (M : ℝ) * (ε0 / x) ≤ 65025 * (ε0 / 0.99) :=
          mul_le_mul hM65 h3 (by positivity) (by norm_num)
        have h5 : (65025 : ℝ) * (ε0 / 0.99) ≤ 0.69 := by
          have : (65025 : ℝ) * ((241 + 1 / 2) / 2 ^ 40 / 0.99) ≤ 0.69 := by norm_num
          have h6 : ε0 / 0.99 ≤ (241 + 1 / 2) / 2 ^ 40 / 0.99 := by gcongr
          linarith
        linarith
      have h6 : Real.exp ((M : ℝ) * (ε0 / x)) ≤ 2 := by
        calc Real.exp ((M : ℝ) * (ε0 / x)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
          _ = 2 := Real.exp_log (by norm_num)
      have hxM : 0 ≤ x ^ M := by positivity
      calc x ^ M * (1 + ε0 / x) ^ M ≤ x ^ M * 2 := by gcongr; exact h1.trans h6
        _ = 2 * x ^ M := by ring
    have hxM1 : x ^ (M + 1) = x ^ M * x := pow_succ x M
    have hKε : K * ε0 = 241 + 1 / 2 := by rw [hε0]; field_simp
    calc K * |θ ^ N - x ^ N|
        ≤ K * (|θ - x| * ((M + 1 : ℕ) : ℝ) * max |θ| |x| ^ M) := by rw [hM]; gcongr
      _ ≤ K * (ε0 * 65025 * (2 * x ^ M)) := by
          gcongr
          · have : ((M + 1 : ℕ) : ℝ) = N := by rw [hM]
            rw [this]; exact hN65
          · exact (pow_le_pow_left₀ hmax0 hmax M).trans hu
      _ = ((K * ε0) * 65025 * 2 / x) * (x ^ M * x) := by field_simp
      _ ≤ 2 ^ 25 * x ^ N := by
          rw [← hxM1, ← hM, hKε]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hxp]
          nlinarith
  have hxN : x ^ N = Real.exp (-(g : ℝ) ^ 2 / (2 * v)) := by
    rw [hx, ← Real.exp_nat_mul, hN]; push_cast; rw [ht]; ring_nf
  have hg2 : (g : ℝ) ^ 2 ≤ 2 ^ 17 := by
    have : (g : ℝ) ≤ 255 := by exact_mod_cast hg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  subst hKd hQ
  obtain ⟨-, -, -, -, -, hE⟩ := Analysis.ea_bounds (by exact_mod_cast hQ0) hQ1 g
  rw [← hxN]
  have hE' : |(((Analysis.ea (qExp w) (mulF (qExp w) (qExp w)) g).1 : ℤ) : ℝ) - 2 ^ 256 * θ ^ N| ≤ (g : ℝ) ^ 2 := by
    rw [hθ, hN]; exact hE
  calc |(((Analysis.ea (qExp w) (mulF (qExp w) (qExp w)) g).1 : ℤ) : ℝ) - 2 ^ 256 * x ^ N|
      ≤ |(((Analysis.ea (qExp w) (mulF (qExp w) (qExp w)) g).1 : ℤ) : ℝ) - 2 ^ 256 * θ ^ N| +
        |2 ^ 256 * θ ^ N - 2 ^ 256 * x ^ N| := abs_sub_le _ _ _
    _ ≤ 2 ^ 17 + 2 ^ 25 * x ^ N := by
        gcongr
        · exact hE'.trans hg2
        · rw [← mul_sub, abs_mul, abs_of_pos hK]; exact hpow

end Rime.Lemmas.Sampler.S.Fix
