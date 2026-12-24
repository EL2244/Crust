import Graupel.Flat.Proof.Peeks.Defs
import Graupel.Flat.Proof.Peeks.Sum
import Graupel.Adaptive.Proof.Second
/-! # Flat Graupel: one opened value against a uniform one -/
noncomputable section
namespace Graupel.Flat.Peeking
open Finset Real Common Graupel.Rejection
open scoped ENNReal

/-- A second-order bound against the uniform distribution, by the mean square of the density less one. -/
theorem renyi_unif_le {β : Type} [Fintype β] [Nonempty β] (p : PMF β) {n : ℕ} (hn : 1 ≤ n) {N κ S : ℝ}
    (hN : N = Fintype.card β) (hκ : 1 ≤ κ) (h : ∀ v, N * (p v).toReal ≤ κ)
    (hS : ∑ v, (N * (p v).toReal - 1) ^ 2 ≤ N * S) :
    renyi n p (unif β) ≤ .ofReal (1 + n * (n - 1) / 2 * S * κ ^ n) := by
  have N0 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  have n1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have one : ∑ v, (p v).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun v _ => p.apply_ne_top v, ← tsum_fintype (L := .unconditional _), p.tsum_coe,
      ENNReal.toReal_one]
  have term (v : β) : p v ^ (n : ℝ) / unif β v ^ ((n : ℝ) - 1) = .ofReal ((N * (p v).toReal) ^ n / N) := by
    have u : unif β v = .ofReal N⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ENNReal.ofReal_inv_of_pos N0, hN, ENNReal.ofReal_natCast]
    rw [u, ← ENNReal.ofReal_toReal (p.apply_ne_top v),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg n),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 N0), ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (inv_pos.2 N0) _),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, rpow_sub (inv_pos.2 N0), rpow_one, rpow_natCast, rpow_natCast, mul_pow,
      inv_pow]
    congr 1
    field_simp
  rw [renyi, tsum_fintype, sum_congr rfl fun v _ => term v, ← ENNReal.ofReal_sum_of_nonneg fun v _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sum_div, div_le_iff₀ N0]
  refine (sum_le_sum fun v _ => Adaptive.pow_le_second (by positivity) (h v) hκ n).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, one, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, ← hN]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ n * (n - 1) / 2))
    (by positivity : 0 ≤ κ ^ n)
  linarith

theorem opened_apply {m : PMF ℕ} (hm : ∀ r, 2 ^ 12 ≤ r → m r = 0) (x : ℤ) (v : Fin P4) :
    ((paired m).map (opened x) v).toReal = ∑ r ∈ range (2 ^ 12), (m r).toReal * noiseChance (v.val - (mask r + x)) := by
  have inner (r : ℕ) : mean Proof.Plan.heads (fun e => ind (opened x (e, r) = v)) =
      Proof.Plan.heads (modP4 (v.val - (mask r + x))) := by
    rw [← mean_ind_eq]
    refine congrArg _ (funext fun e => ind_congr ?_)
    rw [← Proof.Plan.residue_move, opened, add_assoc, eq_comm]
  rw [← mean_ind_eq, mean_map, paired, mean_bind]
  simp only [mean_map]
  rw [mean_comm]
  simp only [inner]
  rw [mean, tsum_eq_sum (s := range (2 ^ 12)) fun r hr => by rw [hm r (not_lt.1 fun h => hr (mem_range.2 h)), zero_mul],
    ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact sum_congr rfl fun r _ => by rw [ENNReal.toReal_mul, Proof.Plan.headLaw_eq]

/-- The density of the opened value is one plus the low band, within `7 · 10⁻¹⁶`. -/
theorem density_near {m : PMF ℕ} (hm : NearEven m) (x : ℤ) (v : Fin P4) :
    |P4 * ((paired m).map (opened x) v).toReal - 1 -
      lowBand.eval P4 (fun _ => 1) ((v.val + (signingPlan.offset - x) : ℤ) : ℝ)| ≤ 7 / 10 ^ 16 := by
  have b := band_near (v.val + (signingPlan.offset - x))
  have z := band_abs ((v.val + (signingPlan.offset - x) : ℤ) : ℝ)
  have e : ∑ l, 1 / 2 ^ 12 * noiseChance (v.val + (signingPlan.offset - x) - signingPlan.maskOf l - signingPlan.offset) =
      ∑ r ∈ range (2 ^ 12), 1 / 2 ^ 12 * noiseChance (v.val - (mask r + x)) := by
    rw [← Fin.sum_univ_eq_sum_range fun r => 1 / 2 ^ 12 * noiseChance (v.val - (mask r + x))]
    exact sum_congr rfl fun l _ => by rw [Proof.Plan.samePlan.2.2.2.1]; congr 2; ring
  have gap : |∑ r ∈ range (2 ^ 12), (m r).toReal * noiseChance (v.val - (mask r + x)) -
      ∑ r ∈ range (2 ^ 12), 1 / 2 ^ 12 * noiseChance (v.val - (mask r + x))| ≤
      2.4e-16 * ∑ r ∈ range (2 ^ 12), 1 / 2 ^ 12 * noiseChance (v.val - (mask r + x)) := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
    have q := Proof.Plan.headLaw_nonneg (v.val - (mask r + x))
    have h := hm.2 r (mem_range.1 hr)
    rw [← sub_mul, abs_mul, abs_of_nonneg q, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ q
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  rw [e] at b
  rw [opened_apply hm.1]
  have t : (0 : ℝ) ≤ P4 := Nat.cast_nonneg _
  have g := mul_le_mul_of_nonneg_left gap t
  rw [← abs_of_nonneg t, ← abs_mul, abs_of_nonneg t, mul_sub, mul_left_comm] at g
  generalize (P4 : ℝ) * ∑ r ∈ range (2 ^ 12), (m r).toReal * noiseChance (v.val - (mask r + x)) = a at *
  generalize (P4 : ℝ) * ∑ r ∈ range (2 ^ 12), 1 / 2 ^ 12 * noiseChance (v.val - (mask r + x)) = u at *
  generalize lowBand.eval P4 (fun _ => 1) _ = w at *
  rw [abs_le] at b z g ⊢
  constructor <;> linarith [b.1, b.2, z.1, z.2, g.1, g.2]

theorem pow_near : (1 + 1 / 2 ^ 33 : ℝ) ^ 4096 ≤ 1001 / 1000 := by
  have a : (1 + 1 / 2 ^ 33 : ℝ) ≤ exp (1 / 2 ^ 33) := (add_comm _ _).trans_le (add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity) a 4096).trans ?_
  rw [← exp_nat_mul]
  exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)

theorem oneUse : OneUse := fun m hm x => by
  have near := density_near hm x
  have sq := band_square (signingPlan.offset - x)
  have top (v : Fin P4) : P4 * ((paired m).map (opened x) v).toReal ≤ 1 + 1 / 2 ^ 33 := by
    have z := (abs_le.1 (band_abs ((v.val + (signingPlan.offset - x) : ℤ) : ℝ))).2
    linarith [(abs_le.1 (near v)).2]
  have each (v : Fin P4) : (P4 * ((paired m).map (opened x) v).toReal - 1) ^ 2 ≤ 1001 / 1000 *
      lowBand.eval P4 (fun _ => 1) ((v.val + (signingPlan.offset - x) : ℤ) : ℝ) ^ 2 + 1001 * (7 / 10 ^ 16) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (near v) 2
    rw [sq_abs] at h
    generalize lowBand.eval P4 (fun _ => 1) _ = w at *
    generalize P4 * ((paired m).map (opened x) v).toReal - 1 = a at *
    nlinarith [sq_nonneg (w - 1000 * (a - w))]
  have all : ∑ v, (P4 * ((paired m).map (opened x) v).toReal - 1) ^ 2 ≤
      (P4 : ℝ) * (1001 / 1000 * (387 / 200 / 769 ^ 8) + 1001 * (7 / 10 ^ 16) ^ 2) := by
    refine (sum_le_sum fun v _ => each v).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    generalize (P4 : ℝ) = t at sq ⊢
    linarith
  have h := renyi_unif_le _ (n := 4096) (by norm_num) (by rw [Fintype.card_fin]) (by norm_num) top all
  rw [Nat.cast_ofNat] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have p := pow_near
  generalize (1 + 1 / 2 ^ 33 : ℝ) ^ 4096 = y at p
  linarith
end Graupel.Flat.Peeking
