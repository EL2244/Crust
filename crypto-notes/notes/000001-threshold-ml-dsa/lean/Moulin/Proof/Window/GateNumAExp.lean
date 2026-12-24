import Moulin.Model.Window.Defs

open Finset

namespace Moulin.Proof.Window.NumA

lemma expBr {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) (hn : 0 < n) {lo hi : ℝ}
    (hlo : lo ≤ ∑ m ∈ range n, x ^ m / m.factorial)
    (hhi : ∑ m ∈ range n, x ^ m / m.factorial + x ^ n * (n + 1) / (n.factorial * n) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi :=
  ⟨hlo.trans (Real.sum_le_exp_of_nonneg h0 n), (Real.exp_bound' h0 h1 hn).trans hhi⟩

lemma absBetween {u v w δ : ℝ} (h1 : u ≤ v) (h2 : v ≤ w) (hu : |u - 1| ≤ δ) (hw : |w - 1| ≤ δ) :
    |v - 1| ≤ δ := by
  rw [abs_le] at *
  constructor <;> linarith [hu.1, hw.2]

lemma rel_of {r s g δ : ℝ} (hs : 0 < s) (hg : r = g * s) (hgb : |g - 1| ≤ δ) : |r - s| ≤ δ * s := by
  rw [hg, show g * s - s = (g - 1) * s by ring, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right hgb hs.le

lemma digPair (c : ℕ) {E lo hi δ : ℝ} (hc : (c : ℝ) ≤ 2 ^ 46) (hb : lo ≤ E ∧ E ≤ hi) (hlo : 0 < lo)
    (h1 : |(c : ℝ) / 2 ^ 46 * (1 + lo) - 1| ≤ δ) (h2 : |(c : ℝ) / 2 ^ 46 * (1 + hi) - 1| ≤ δ)
    (h3 : |(1 - (c : ℝ) / 2 ^ 46) * (1 + 1 / hi) - 1| ≤ δ)
    (h4 : |(1 - (c : ℝ) / 2 ^ 46) * (1 + 1 / lo) - 1| ≤ δ) :
    |(c : ℝ) / 2 ^ 46 - 1 / (1 + E)| ≤ δ * (1 / (1 + E)) ∧
      |(1 - (c : ℝ) / 2 ^ 46) - (1 - 1 / (1 + E))| ≤ δ * (1 - 1 / (1 + E)) := by
  obtain ⟨hl, hh⟩ := hb
  have hE0 : 0 < E := lt_of_lt_of_le hlo hl
  have hc0 : (0 : ℝ) ≤ (c : ℝ) / 2 ^ 46 := by positivity
  have hc1 : 0 ≤ 1 - (c : ℝ) / 2 ^ 46 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hc
  constructor
  · refine rel_of (by positivity) (g := (c : ℝ) / 2 ^ 46 * (1 + E)) (by field_simp) ?_
    refine absBetween ?_ ?_ h1 h2
    · have := mul_le_mul_of_nonneg_left hl hc0; linarith
    · have := mul_le_mul_of_nonneg_left hh hc0; linarith
  · have e1 : 1 - 1 / (1 + E) = E / (1 + E) := by field_simp; ring
    rw [e1]
    refine rel_of (by positivity) (g := (1 - (c : ℝ) / 2 ^ 46) * (1 + 1 / E)) (by field_simp; ring) ?_
    refine absBetween ?_ ?_ h3 h4
    · have : 1 / hi ≤ 1 / E := one_div_le_one_div_of_le hE0 hh
      have := mul_le_mul_of_nonneg_left this hc1; linarith
    · have : 1 / E ≤ 1 / lo := one_div_le_one_div_of_le hlo hl
      have := mul_le_mul_of_nonneg_left this hc1; linarith

lemma bE0 : ((5003789414840540782209620961059031216009 : ℝ) / 5000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 0)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 0)) ≤ ((250189470742027039110481048053708520963 : ℝ) / 250000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 8 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE1 : ((400606536129123864525089129236218709541 : ℝ) / 400000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 1)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 1)) ≤ ((2503790850807024153281807059664184950667 : ℝ) / 2500000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 8 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE2 : ((10030349799335939011333215931899761266731 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 2)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 2)) ≤ ((10030349799335939011333215932559653509197 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 9 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE3 : ((2012158341940770239814352346370360644407 : ℝ) / 2000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 3)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 3)) ≤ ((10060791709703851199071761732054527514119 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 10 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE4 : ((2530488245651143532436929609193490416339 : ℝ) / 2500000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 4)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 4)) ≤ ((1265244122825571766218464804625103271133 : ℝ) / 1250000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 11 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE5 : ((5122696609102881707762272847577759161821 : ℝ) / 5000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 5)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 5)) ≤ ((10245393218205763415524545696087648153491 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 12 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE6 : ((5248404109782832486394886561214196613929 : ℝ) / 5000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 6)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 6)) ≤ ((1049680821956566497278977313658415287907 : ℝ) / 1000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 13 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE7 : ((2203659655966826108649603616622885576053 : ℝ) / 2000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 7)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 7)) ≤ ((1377287284979266317906002261032217770297 : ℝ) / 1250000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 15 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE8 : ((12140289698339576009995771907988732071753 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 8)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 8)) ≤ ((6070144849169788004997885965561989479569 : ℝ) / 5000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 17 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE9 : ((14738663395961003347579454159014346633681 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 9)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 9)) ≤ ((14738663395961003347579454184671970981879 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 20 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bE10 : ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 2 ^ (31 + 10)) ∧ Real.exp (1 / 2834602974720 * 2 ^ (31 + 10)) ≤ ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 24 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

end Moulin.Proof.Window.NumA
