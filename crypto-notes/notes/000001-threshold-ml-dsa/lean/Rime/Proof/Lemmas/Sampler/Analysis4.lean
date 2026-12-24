import Rime.Proof.Lemmas.Sampler.Analysis2
import Rime.Proof.Lemmas.Sampler.Analysis3

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis

structure J0 (num den : ℕ) : Prop where
  den_pos : 0 < den
  lo : den ≤ 4 * num
  hi : num ≤ 496 * den

variable {num den : ℕ}

theorem J0.num_pos (h : J0 num den) : 0 < num := by have := h.den_pos; have := h.lo; omega

noncomputable def Vr (num den : ℕ) : ℝ := (num : ℝ) / den

theorem J0.V_pos (h : J0 num den) : 0 < Vr num den := by
  unfold Vr; have := h.num_pos; have := h.den_pos; positivity

theorem J0.V_ge (h : J0 num den) : (1 : ℝ) / 4 ≤ Vr num den := by
  unfold Vr
  have hd : (0 : ℝ) < den := by exact_mod_cast h.den_pos
  rw [le_div_iff₀ hd]; have := h.lo; have : (den : ℝ) ≤ 4 * num := by exact_mod_cast this
  linarith

theorem J0.V_le (h : J0 num den) : Vr num den ≤ 496 := by
  unfold Vr
  have hd : (0 : ℝ) < den := by exact_mod_cast h.den_pos
  rw [div_le_iff₀ hd]; have := h.hi; exact_mod_cast this

theorem wInv_nil : wInv num den [] = Int.fdiv (one * den * 4) (4 * num) := by
  simp [wInv, Asum]

theorem J0.w_nonneg (h : J0 num den) : 0 ≤ wInv num den [] := by
  rw [wInv_nil, fdiv_eq (by have := h.num_pos; omega)]
  exact Int.ediv_nonneg (by unfold one; positivity) (by omega)

theorem J0.w_bounds (h : J0 num den) :
    (2 : ℝ) ^ 256 / Vr num den - 1 < (wInv num den [] : ℝ) ∧ (wInv num den [] : ℝ) ≤ 2 ^ 256 / Vr num den := by
  have hn : (0 : ℤ) < 4 * num := by have := h.num_pos; omega
  have e : ((one * den * 4 : ℤ) : ℝ) / ((4 * num : ℤ) : ℝ) = 2 ^ 256 / Vr num den := by
    unfold one Vr; push_cast
    have : (num : ℝ) ≠ 0 := by exact_mod_cast h.num_pos.ne'
    have : (den : ℝ) ≠ 0 := by exact_mod_cast h.den_pos.ne'
    field_simp
    norm_num
  rw [wInv_nil]
  refine ⟨?_, ?_⟩
  · have := lt_fdiv (a := one * den * 4) hn; rwa [e] at this
  · have := fdiv_le (a := one * den * 4) hn; rwa [e] at this

theorem J0.x_bounds (h : J0 num den) :
    1 / (2 * Vr num den) - 1 / 2 ^ 257 < (wInv num den [] : ℝ) / 2 ^ 257 ∧
      (wInv num den [] : ℝ) / 2 ^ 257 ≤ 1 / (2 * Vr num den) ∧
      0 ≤ (wInv num den [] : ℝ) / 2 ^ 257 ∧ (wInv num den [] : ℝ) / 2 ^ 257 ≤ 2 := by
  obtain ⟨h1, h2⟩ := h.w_bounds
  have hV := h.V_pos
  have hV4 := h.V_ge
  have hw0 : (0 : ℝ) ≤ wInv num den [] := by exact_mod_cast h.w_nonneg
  have e1 : (2 : ℝ) ^ 256 / Vr num den / 2 ^ 257 = 1 / (2 * Vr num den) := by
    rw [pow_succ]; field_simp
  have e2 : (1 : ℝ) / (2 * Vr num den) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h257 : (0 : ℝ) < 2 ^ 257 := by positivity
  refine ⟨?_, ?_, by positivity, ?_⟩
  · rw [← e1, ← sub_div]; exact div_lt_div_of_pos_right h1 h257
  · rw [← e1]; exact div_le_div_of_nonneg_right h2 h257.le
  · calc (wInv num den [] : ℝ) / 2 ^ 257 ≤ 2 ^ 256 / Vr num den / 2 ^ 257 :=
          div_le_div_of_nonneg_right h2 h257.le
      _ = 1 / (2 * Vr num den) := e1
      _ ≤ 2 := e2

noncomputable def qJ (num den : ℕ) : ℤ := qExp (wInv num den [])

noncomputable def xJ (num den : ℕ) : ℝ := (wInv num den [] : ℝ) / 2 ^ 257

theorem J0.q_near (h : J0 num den) : |((qJ num den : ℤ) : ℝ) - 2 ^ 256 * Real.exp (-xJ num den)| ≤ 241 :=
  q_bound h.w_nonneg h.x_bounds.2.2.2

theorem exp_neg_le_inv {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 / (1 + t) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])

theorem J0.q_pos (h : J0 num den) : 0 < qJ num den := by
  have hq := h.q_near
  have hx := h.x_bounds
  have he : Real.exp (-2) ≤ Real.exp (-xJ num den) := Real.exp_le_exp.2 (by unfold xJ; linarith [hx.2.2.2])
  have he2 : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    have := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  rw [abs_le] at hq
  have : (0 : ℝ) < qJ num den := by nlinarith
  exact_mod_cast this

theorem J0.q_le (h : J0 num den) : ((qJ num den : ℤ) : ℝ) ≤ 2 ^ 256 := by
  have hq := h.q_near
  have hx := h.x_bounds
  have hV := h.V_le
  have hV0 := h.V_pos
  have hx1 : (1 : ℝ) / 1000 ≤ xJ num den := by
    unfold xJ
    have : (1 : ℝ) / 992 ≤ 1 / (2 * Vr num den) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h257 : (1 : ℝ) / 2 ^ 257 ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num
    linarith [hx.1]
  have he : Real.exp (-xJ num den) ≤ 1 / (1 + 1 / 1000) := by
    calc Real.exp (-xJ num den) ≤ 1 / (1 + xJ num den) := exp_neg_le_inv (by linarith)
      _ ≤ 1 / (1 + 1 / 1000) := by gcongr
  rw [abs_le] at hq
  have : (2 : ℝ) ^ 256 * (1 / (1 + 1 / 1000)) + 241 ≤ 2 ^ 256 := by norm_num
  nlinarith

theorem exp72_le : Real.exp 72 ≤ 2 ^ 104 := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.exp (104 * Real.log 2) = 2 ^ 104 := by
    rw [show (104 : ℝ) = ((104 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← h2]
  exact Real.exp_le_exp.2 (by linarith)

theorem J0.e_close (h : J0 num den) {k : ℕ} (hk : (k : ℝ) ^ 2 ≤ 144 * Vr num den) :
    |(((ea (qJ num den) (mulF (qJ num den) (qJ num den)) k).1 : ℤ) : ℝ) - 2 ^ 256 * gau (Vr num den) k| ≤
      2 ^ 129 * gau (Vr num den) k := by
  have hV := h.V_pos
  have hVle := h.V_le
  obtain ⟨-, -, -, -, -, hE⟩ := ea_bounds (le_of_lt h.q_pos) h.q_le k
  have hq := h.q_near
  have hxb := h.x_bounds
  have hq0 := h.q_pos
  have hq1 := h.q_le
  rw [show (wInv num den [] : ℝ) / 2 ^ 257 = xJ num den from rfl] at hxb
  generalize (ea (qJ num den) (mulF (qJ num den) (qJ num den)) k).1 = Ek at hE ⊢
  generalize qJ num den = q at *
  generalize Vr num den = V at *
  generalize xJ num den = x at *
  have hθ0 : 0 ≤ (q : ℝ) / 2 ^ 256 := div_nonneg (by exact_mod_cast hq0.le) two256_pos.le
  have hθ1 : (q : ℝ) / 2 ^ 256 ≤ 1 := (div_le_one two256_pos).2 hq1
  generalize hθ : (q : ℝ) / 2 ^ 256 = θ at *
  have hu0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hu1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hxb.2.2.1])
  generalize hu : Real.exp (-x) = u at *
  have hθu : |θ - u| ≤ 241 / 2 ^ 256 := by
    have e : θ - u = ((q : ℝ) - 2 ^ 256 * u) / 2 ^ 256 := by rw [← hθ]; field_simp
    rw [e, abs_div, abs_of_pos two256_pos]
    exact div_le_div_of_nonneg_right hq two256_pos.le
  have hpow : |θ ^ (k ^ 2) - u ^ (k ^ 2)| ≤ (k : ℝ) ^ 2 * (241 / 2 ^ 256) := by
    refine (abs_pow_sub_pow_le θ u (k ^ 2)).trans ?_
    have hm : max |θ| |u| ^ (k ^ 2 - 1) ≤ 1 := by
      apply pow_le_one₀ (le_max_of_le_left (abs_nonneg _))
      rw [abs_of_nonneg hθ0, abs_of_nonneg hu0]; exact max_le hθ1 hu1
    calc |θ - u| * ((k ^ 2 : ℕ) : ℝ) * max |θ| |u| ^ (k ^ 2 - 1)
        ≤ (241 / 2 ^ 256) * ((k ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ = (k : ℝ) ^ 2 * (241 / 2 ^ 256) := by push_cast; ring
  have hu : |u ^ (k ^ 2) - gau V k| ≤ gau V k * (2 * ((k : ℝ) ^ 2 / 2 ^ 257)) := by
    have e1 : u ^ (k ^ 2) = Real.exp (-((k : ℝ) ^ 2 * x)) := by
      rw [← hu, ← Real.exp_nat_mul]; push_cast; ring_nf
    have e2 : u ^ (k ^ 2) - gau V k = gau V k * (Real.exp ((k : ℝ) ^ 2 / (2 * V) - (k : ℝ) ^ 2 * x) - 1) := by
      rw [e1]; unfold gau; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [e2, abs_mul, abs_of_pos (gau_pos _ _)]
    have ht0 : 0 ≤ (k : ℝ) ^ 2 / (2 * V) - (k : ℝ) ^ 2 * x := by
      have : (k : ℝ) ^ 2 * x ≤ (k : ℝ) ^ 2 * (1 / (2 * V)) := by
        apply mul_le_mul_of_nonneg_left hxb.2.1 (sq_nonneg _)
      rw [mul_one_div] at this; linarith
    have ht1 : (k : ℝ) ^ 2 / (2 * V) - (k : ℝ) ^ 2 * x ≤ (k : ℝ) ^ 2 / 2 ^ 257 := by
      have : (k : ℝ) ^ 2 * (1 / (2 * V) - 1 / 2 ^ 257) ≤ (k : ℝ) ^ 2 * x :=
        mul_le_mul_of_nonneg_left hxb.1.le (sq_nonneg _)
      have e3 : (k : ℝ) ^ 2 * (1 / (2 * V) - 1 / 2 ^ 257) = (k : ℝ) ^ 2 / (2 * V) - (k : ℝ) ^ 2 / 2 ^ 257 := by ring
      linarith
    have hk2 : (k : ℝ) ^ 2 ≤ 144 * 496 := by nlinarith
    have ht2 : |(k : ℝ) ^ 2 / (2 * V) - (k : ℝ) ^ 2 * x| ≤ 1 := by
      rw [abs_of_nonneg ht0]
      refine ht1.trans ?_
      rw [div_le_one (by positivity)]; calc (k : ℝ) ^ 2 ≤ 144 * 496 := hk2
        _ ≤ 2 ^ 257 := by norm_num
    have := Real.abs_exp_sub_one_le ht2
    rw [abs_of_nonneg ht0] at this
    exact mul_le_mul_of_nonneg_left (this.trans (by linarith)) (gau_pos V k).le
  have hEkx : |(Ek : ℝ) - 2 ^ 256 * gau V k| ≤ 243 * (k : ℝ) ^ 2 := by
    have e : (Ek : ℝ) - 2 ^ 256 * gau V k =
        ((Ek : ℝ) - 2 ^ 256 * θ ^ (k ^ 2)) + 2 ^ 256 * (θ ^ (k ^ 2) - u ^ (k ^ 2)) +
          2 ^ 256 * (u ^ (k ^ 2) - gau V k) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos two256_pos]
    have hg1 : gau V k ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (k : ℝ) ^ 2 / (2 * V) := by positivity
      rw [neg_div]; linarith)
    have hk0 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    calc |(Ek : ℝ) - 2 ^ 256 * θ ^ (k ^ 2)| + 2 ^ 256 * |θ ^ (k ^ 2) - u ^ (k ^ 2)| +
          2 ^ 256 * |u ^ (k ^ 2) - gau V k|
        ≤ ((k ^ 2 : ℕ) : ℝ) + 2 ^ 256 * ((k : ℝ) ^ 2 * (241 / 2 ^ 256)) +
          2 ^ 256 * (gau V k * (2 * ((k : ℝ) ^ 2 / 2 ^ 257))) := by
          push_cast at hE ⊢
          gcongr
      _ = (k : ℝ) ^ 2 * (1 + 241 + gau V k) := by
          first
          | (push_cast; rw [pow_succ]; field_simp; ring)
          | (push_cast; rw [pow_succ]; field_simp)
      _ ≤ 243 * (k : ℝ) ^ 2 := by nlinarith
  refine hEkx.trans ?_
  have hg : Real.exp (-72) ≤ gau V k := by
    unfold gau
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith
  have h72 : (1 : ℝ) / 2 ^ 104 ≤ Real.exp (-72) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) exp72_le
  have hk2 : (k : ℝ) ^ 2 ≤ 144 * 496 := by nlinarith
  calc 243 * (k : ℝ) ^ 2 ≤ 243 * (144 * 496) := by gcongr
    _ ≤ 2 ^ 129 * (1 / 2 ^ 104) := by norm_num
    _ ≤ 2 ^ 129 * gau V k := by gcongr; exact h72.trans hg

end Rime.Lemmas.Sampler.Analysis
