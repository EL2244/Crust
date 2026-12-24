import Graupel.Proof.NoiseTailColumn
import Graupel.Proof.RangeUnion
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_eq chance_mono chance_exists_le chance_or)
open scoped ENNReal Nat

theorem exp_cut (d : ℕ) {y Y : ℝ} (h0 : 0 ≤ y) (h : y ≤ Y) (pos : 0 < Y) :
    exp y ≤ ∑ m ∈ range d, y ^ m / m ! + (y / Y) ^ d * exp Y := by
  have series (x : ℝ) : HasSum (fun m : ℕ => x ^ m / m !) (exp x) := exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x
  have first : HasSum (fun m => if m ∈ range d then y ^ m / m ! else 0) (∑ m ∈ range d, y ^ m / m !) := by
    have := hasSum_sum_of_ne_finset_zero (s := range d) (f := fun m => if m ∈ range d then y ^ m / m ! else 0)
      (L := .unconditional _) fun m hm => if_neg hm
    rwa [sum_congr rfl fun m hm => if_pos hm] at this
  refine hasSum_le (fun m => ?_) (series y) (first.add ((series Y).mul_left _))
  split_ifs with c
  · exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mem_range.not.1 c))
    rw [zero_add, ← mul_div_assoc, pow_add, pow_add, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ pos.ne']
    gcongr

def reach : Fin 5 → ℚ := ![25 / 100, 59 / 100, 1, 170 / 100, 289 / 100]
def share : Fin 5 → ℚ := ![7911 / 10 ^ 4, 2069 / 10 ^ 4, 2628 / 10 ^ 6, 1386 / 10 ^ 11, 2073 / 10 ^ 28]
def cost : Fin 5 → ℕ := ![237, 1343, 4031, 13097, 49944]
def mixed (m : ℕ) : ℚ := ∑ i, share i * ((reach i ^ 2 / 4) ^ m / (m ! : ℚ) ^ 2)
theorem checks : (∀ m ∈ range 92, (31 / 1000) ^ m / (m ! : ℚ) ≤ mixed m) ∧ expQ 91760 / 2960 ^ 92 ≤ mixed 92 ∧
    (∀ i, 0 ≤ share i ∧ |reach i| ≤ 5 ∧ 241 / 2 * (reach i ^ 2 / 32 + 22 / 10000 * (reach i ^ 2) ^ 2) ≤ cost i / 1000) ∧
    ∑ i, share i * expQ (cost i) ≤ 197 / 100 := by decide +kernel
theorem exp_le_mix {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 2960) :
    exp (0.031 * t) ≤ ∑ i, share i * bessel 92 (reach i ^ 2 * t / 4) := by
  have e : ∑ i, share i * bessel 92 (reach i ^ 2 * t / 4) = ∑ m ∈ range 93, mixed m * t ^ m := by
    simp only [bessel, mixed, mul_sum, Rat.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by push_cast; ring
  rw [e, sum_range_succ]
  refine (exp_cut 92 (Y := 0.031 * 2960) (by positivity) (by linarith) (by norm_num)).trans
    (add_le_add (sum_le_sum fun m hm => ?_) ?_)
  · have : ((31 / 1000) ^ m / m ! : ℝ) ≤ mixed m := by simpa using (Rat.cast_le (K := ℝ)).2 (checks.1 m hm)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (pow_nonneg h0 m))
    rw [mul_pow, show (0.031 : ℝ) = 31 / 1000 by norm_num]; ring
  · have : (expQ 91760 / 2960 ^ 92 : ℝ) ≤ mixed 92 := by exact_mod_cast checks.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (pow_nonneg h0 92))
    rw [mul_div_mul_left _ _ (by norm_num), div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
    gcongr
    exact exp_le_cast _ (by norm_num)
def portion (x : Fin 5 × Turn 92) : ℝ := share x.1 * (1 / (2 * (2 * (92 : ℕ) + 1)))
theorem share_pos (i : Fin 5) : (0 : ℝ) ≤ share i := by exact_mod_cast (checks.2.2.1 i).1
theorem exp_le_turns {w : ℂ} (h : ‖w‖ ^ 2 ≤ 2960) :
    exp (0.031 * ‖w‖ ^ 2) ≤ ∑ x : Fin 5 × Turn 92, portion x * exp (reach x.1 * (turn x.2 * w).re) := by
  refine (exp_le_mix (sq_nonneg _) h).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (bessel_le ..) (share_pos i)).trans (le_of_eq ?_)
  simp only [mul_sum, portion, mul_assoc]
theorem mixture_mean : ∑ x : Fin 5 × Turn 92, portion x * exp (120.5 * growth (reach x.1 ^ 2)) ≤ 1.97 := by
  have top : (∑ i, share i * expQ (cost i) : ℝ) ≤ 197 / 100 := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 checks.2.2.2
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => ?_).trans (top.trans (by norm_num))
  have : (241 / 2 * (reach i ^ 2 / 32 + 22 / 10000 * (reach i ^ 2) ^ 2) : ℝ) ≤ cost i / 1000 := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).2 (checks.2.2.1 i).2.2
  have := mul_le_mul_of_nonneg_left (exp_le_cast (x := 120.5 * growth (reach i ^ 2)) (cost i) (by unfold growth; linarith))
    (share_pos i)
  simp only [portion, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; linarith

theorem below_cut (σ : Emb) : Reshare.Range.chance (partsOf sparseTernary) (fun v => (∀ i, ‖column σ v i‖ ^ 2 ≤ 2960) ∧
    ex < 256 * ∑ i, ‖column σ v i‖ ^ 2) ≤ .ofReal (exp (-273) * 1.97 ^ 256) := by
  have pos (x) : 0 ≤ portion x := mul_nonneg (share_pos _) (by positivity)
  have := mean_mixed (partsOf sparseTernary) (fun k (x : Fin 5 × Turn 92) v => reach x.1 * (turn x.2 * column σ v k).re)
    (L := fun x => 120.5 * growth (reach x.1 ^ 2)) pos fun g => columns_tilt σ
      (fun k => by exact_mod_cast (checks.2.2.1 (g k).1).2.1) fun k => norm_turn (g k).2
  rw [chance_eq, ENNReal.ofReal_mul (exp_pos _).le]
  refine (mean_mono _ fun v _ => ?_).trans ((mean_mul ..).trans_le (mul_le_mul_right (this.trans ?_) _))
  · refine (Classical.em _).elim (fun c => (ind_le_one _).trans ?_) fun c => (if_neg c).trans_le zero_le
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.one_le_ofReal.2 (le_trans ?_ (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun k _ => exp_le_turns (c.1 k)) (exp_pos _).le))
    rw [← exp_sum, ← exp_add, ← mul_sum]
    exact one_le_exp (by have := c.2; unfold ex at this; linarith)
  · rw [Fintype.card_fin]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (pos x) (exp_pos _).le) mixture_mean _)
theorem line : Line := by
  let at0 (r : Fin 4 × Fin 6 × Fin 10) : Emb := emb (r.1, r.2, 0)
  have wide := chance_exists_le (partsOf sparseTernary) (fun (x : (Fin 4 × Fin 6 × Fin 10) × Fin 256) v =>
    2960 < ‖column (at0 x.1) v x.2‖ ^ 2) _ fun x => radial _ (fun v => column (at0 x.1) v x.2) 120 (u := 3.08) (by norm_num)
      fun e he => column_tilt _ _ (by norm_num [abs_le]) he
  have rows := chance_exists_le (partsOf sparseTernary) _ _ fun r => below_cut (at0 r)
  refine le_trans (chance_mono _ fun v _ h => ?_) ((chance_or ..).trans ((add_le_add wide rows).trans ?_))
  · obtain ⟨σ, h⟩ := h
    obtain ⟨t, rfl⟩ := emb_bijective.2 σ
    rw [show odd (emb t) = odd (at0 (t.1, t.2.1)) from odd_emb.2 ⟨rfl, rfl⟩, row_energy] at h
    by_cases c : ∀ i, ‖column (at0 (t.1, t.2.1)) v i‖ ^ 2 ≤ 2960
    · exact .inr ⟨_, c, h⟩
    · obtain ⟨i, hi⟩ := not_forall.1 c
      exact .inl ⟨(_, i), not_le.1 hi⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    refine (add_le_add (union_le _ 59580 120 134 7019 (by norm_num [growth]) (by norm_num) (by norm_num) (by decide +kernel))
      (d := .ofReal (1 / 2 ^ 134)) ?_).trans ?_
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), exp_neg, show (273 : ℝ) = (273 : ℕ) * 1 by norm_num,
        exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_anti₀
        (by positivity) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 273)) (by positivity)) (by positivity)) ?_)
      have : ((4 * (6 * 10) : ℕ) * (((27182818283 / 10 ^ 10) ^ 273)⁻¹ * (197 / 100) ^ 256) : ℚ) ≤ 1 / 2 ^ 134 := by
        decide +kernel
      rw [show (2.7182818283 : ℝ) = 27182818283 / 10 ^ 10 by norm_num, show (1.97 : ℝ) = 197 / 100 by norm_num]
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
        using (Rat.cast_le (K := ℝ)).2 this
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (Up.Sums.Wit.small_le 133 (by norm_num)))
end Graupel.Proof.Noise.Tail
