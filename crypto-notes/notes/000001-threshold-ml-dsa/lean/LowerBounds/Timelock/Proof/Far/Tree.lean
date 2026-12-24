import LowerBounds.Timelock.Proof.Far.Defs
/-! The tree lemma: splitting a gap again and again costs at least `G log₂(G / 2L₀) + L₀`, and the least rate over all gaps. -/
namespace LowerBounds.Timelock.Far
open Real

theorem ln2_pos : 0 < log 2 := log_pos (by norm_num)

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : y - x ≤ y * (log y - log x) := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h2 : y * (log x - log y) ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h hy.le
  have h3 : y * (x / y - 1) = x - y := by field_simp
  nlinarith

noncomputable def ph (L0 G : ℝ) : ℝ := G * (log G - log L0 - log 2) + L0 * log 2

theorem g_eq {L0 G : ℝ} (h0 : 0 < L0) (h : L0 ≤ G) : g L0 G = ph L0 G / log 2 := by
  have hG : 0 < G := h0.trans_le h
  have := ln2_pos
  simp only [g, gk, if_pos h, ph, logb]
  rw [log_div hG.ne' (by positivity), log_mul (by norm_num) h0.ne']
  field_simp
  ring

theorem ph_self (L0 : ℝ) : ph L0 L0 = 0 := by simp only [ph]; ring

theorem ph_mono {L0 x y : ℝ} (h0 : 0 < L0) (hx : L0 ≤ x) (hxy : x ≤ y) : ph L0 x ≤ ph L0 y := by
  have hx0 : 0 < x := h0.trans_le hx
  have t := tangent hx0 (hx0.trans_le hxy)
  have l1 : log L0 ≤ log x := log_le_log h0 hx
  have l2 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have : 0 ≤ (y - x) * (1 + (log x - log L0 - log 2)) := mul_nonneg (by linarith) (by linarith)
  simp only [ph]; nlinarith

theorem ph_split {L0 a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ph L0 (a + b) ≤ (a + b - L0) * log 2 + ph L0 a + ph L0 b := by
  have hm : 0 < (a + b) / 2 := by positivity
  have t1 := tangent hm ha
  have t2 := tangent hm hb
  rw [log_div (by positivity) (by norm_num)] at t1 t2
  simp only [ph]; nlinarith

theorem ph_root {L0 G : ℝ} (h0 : 0 < L0) (h1 : L0 ≤ G) (h2 : G ≤ 2 * L0) : ph L0 G ≤ (G - L0) * log 2 := by
  have hG : 0 < G := h0.trans_le h1
  have t1 := tangent hG h0
  have t2 := tangent hG (show 0 < 2 * L0 by positivity)
  rw [log_mul (by norm_num) h0.ne'] at t2
  have a1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 2 * L0 - G by linarith)
  have a2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ G - L0 by linarith)
  have key : L0 * (G * (log G - log L0)) ≤ L0 * (2 * (G - L0) * log 2) := by nlinarith
  have := le_of_mul_le_mul_left key h0
  simp only [ph]; nlinarith

theorem g_nonneg {L0 : ℝ} (h0 : 0 < L0) (G : ℝ) : 0 ≤ g L0 G := by
  by_cases h : L0 ≤ G
  · rw [g_eq h0 h]
    have := ph_mono h0 le_rfl h
    rw [ph_self] at this
    exact div_nonneg this ln2_pos.le
  · simp [g, gk, h]

theorem step_small {L0 a b : ℝ} (h0 : 0 < L0) (ha : a < L0) (hG : 2 * L0 < a + b) :
    g L0 (a + b) ≤ (a + b - L0) + g L0 b := by
  have hb : L0 ≤ b := by linarith
  have s := ph_split (L0 := L0) h0 (show 0 < a + b - L0 by linarith)
  have m := ph_mono h0 (show L0 ≤ a + b - L0 by linarith) (show a + b - L0 ≤ b by linarith)
  rw [ph_self, show L0 + (a + b - L0) = a + b by ring] at s
  have := ln2_pos
  rw [g_eq h0 hb, g_eq h0 (by linarith), div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']
  linarith

theorem g_step {L0 a b : ℝ} (h0 : 0 < L0) (ha : 0 < a) (hb : 0 < b) :
    g L0 (a + b) ≤ max (a + b - L0) 0 + g L0 a + g L0 b := by
  have na := g_nonneg h0 a
  have nb := g_nonneg h0 b
  have m1 := le_max_left (a + b - L0) 0
  have m2 := le_max_right (a + b - L0) 0
  have l2 := ln2_pos
  by_cases h1 : L0 ≤ a + b
  · by_cases h2 : a + b ≤ 2 * L0
    · have := ph_root h0 h1 h2
      rw [g_eq h0 h1, div_le_iff₀ l2]
      nlinarith
    · push Not at h2
      by_cases h3 : a < L0
      · have := step_small h0 h3 h2; linarith
      · by_cases h4 : b < L0
        · have := step_small h0 h4 (by linarith : 2 * L0 < b + a)
          rw [add_comm b a] at this; linarith
        · push Not at h3 h4
          have s := ph_split (L0 := L0) ha hb
          rw [g_eq h0 h1, g_eq h0 h3, g_eq h0 h4, div_le_iff₀ l2, add_mul, add_mul, div_mul_cancel₀ _ l2.ne',
            div_mul_cancel₀ _ l2.ne']
          nlinarith
  · have : g L0 (a + b) = 0 := by simp [g, gk, h1]
    linarith

theorem g_one {L0 : ℝ} (h : 1 ≤ L0) : g L0 1 ≤ 0 := by
  by_cases h1 : L0 ≤ 1
  · have : L0 = 1 := le_antisymm h1 h
    subst this
    rw [g_eq one_pos le_rfl, ph_self]; simp
  · simp [g, gk, h1]

theorem Tr.size_pos (t : Tr) : 0 < t.size := by
  induction t with
  | leaf => simp [Tr.size]
  | node l r il ir => simp only [Tr.size]; omega

theorem treeLemma : TreeLemma 2 := by
  intro L0 h t
  induction t with
  | leaf => simpa [Tr.size, Tr.cost] using g_one h
  | node l r il ir =>
    have s := g_step (L0 := L0) (a := l.size) (b := r.size) (by linarith) (by exact_mod_cast l.size_pos)
      (by exact_mod_cast r.size_pos)
    simp only [Tr.size, Tr.cost, Nat.cast_add]
    simp only [g] at s
    linarith

noncomputable def rate (L L0 : ℝ) : ℝ := logb 2 (L / L0) + offset

theorem rate_mul {L L0 : ℝ} (hL : 0 < L) (h0 : 0 < L0) :
    rate L L0 * log 2 = log L - log L0 + log (log 2) - log 2 + 1 := by
  have := ln2_pos
  simp only [rate, offset, logb]
  rw [log_div hL.ne' h0.ne']
  field_simp
  ring

theorem rate_le_big {L L0 l : ℝ} (hL : 0 < L) (h0 : 0 < L0) (hl : L0 ≤ l) : rate L L0 * l - (L - L0) ≤ g L0 l := by
  have l2 := ln2_pos
  have hl0 : 0 < l := h0.trans_le hl
  have t := tangent (mul_pos hL l2) hl0
  rw [log_mul hL.ne' l2.ne'] at t
  have r := rate_mul hL h0
  rw [g_eq h0 hl, le_div_iff₀ l2]
  have : (rate L L0 * l - (L - L0)) * log 2 = l * (rate L L0 * log 2) - (L - L0) * log 2 := by ring
  rw [this, r]
  simp only [ph]; nlinarith

theorem rate_le {L L0 l : ℝ} (h0 : 0 < L0) (hL : L0 ≤ L) (hl : 0 < l) : rate L L0 * l - (L - L0) ≤ g L0 l := by
  by_cases h : L0 ≤ l
  · exact rate_le_big (h0.trans_le hL) h0 h
  · have b := rate_le_big (h0.trans_le hL) h0 le_rfl
    rw [g_eq h0 le_rfl, ph_self, zero_div] at b
    have : g L0 l = 0 := by simp [g, gk, h]
    rw [this]
    push Not at h
    by_cases hr : 0 ≤ rate L L0
    · nlinarith
    · push Not at hr; nlinarith

theorem offset_mul : offset * log 2 = log (log 2) - log 2 + 1 := by
  have := ln2_pos
  simp only [offset, logb]; field_simp

theorem offset_gt : -0.0861 < offset := by
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have e : (1.4427 : ℝ) ≤ exp 0.36653 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h : -0.36653 < log (log 2) := by
    rw [lt_log_iff_exp_lt ln2_pos, exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith
  have := offset_mul
  by_contra hc
  push Not at hc
  nlinarith

theorem offset_lt : offset < -0.086 := by
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have e : exp 0.36647 ≤ (1.44266 : ℝ) := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (n := 6) (by norm_num)) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h : log (log 2) < -0.36647 := by
    rw [log_lt_iff_lt_exp ln2_pos, exp_neg, lt_inv_comm₀ ln2_pos (exp_pos _)]
    refine lt_of_le_of_lt e ?_
    rw [lt_inv_comm₀ (by norm_num) ln2_pos]
    refine lt_of_lt_of_le b ?_
    norm_num
  have := offset_mul
  by_contra hc
  push Not at hc
  nlinarith

end LowerBounds.Timelock.Far
