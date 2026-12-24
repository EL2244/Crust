import MoulinCores.Statement.Sampled
import MoulinCores.Proof.Gauss
import Moulin.Proof.Games.Eng.All
import Common.Ladder.Proof.Convolve

/-! # The chains and the rounding lie under a move followed by an exact draw -/
noncomputable section
namespace MoulinCores.Sampled
open Common Common.Gauss Moulin.Sampler Shared.Games.Engine Real Classical
open Finset hiding image
open scoped ENNReal

/-! ## One chain, with the cheap first sum -/
theorem first_sum {G : ℝ} (hp : Near (draw 13.2 155 16) 13.2 G) {k : ℕ} (hk : k ≤ 6) :
    Near (value (draw 13.2 155 16) [1, k]) (spread 13.2 [1, k]) (G * G * (1 + 2 ^ (-130 : ℝ))) := by
  have k6 : (k : ℝ) ^ 2 ≤ 36 := by have : (k : ℝ) ≤ 6 := by exact_mod_cast hk
                                   nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have e : √((13.2 : ℝ) ^ 2 + k ^ 2 * 13.2 ^ 2) = spread 13.2 [1, k] := by
    simp only [spread, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show (13.2 : ℝ) ^ 2 + k ^ 2 * 13.2 ^ 2 = 13.2 ^ 2 * ((1 : ℕ) ^ 2 + (k ^ 2 + 0)) by push_cast; ring, sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]
  have hj := join _ _ _ _ _ _ 2.17 k hp hp (by norm_num) (by norm_num) (by norm_num)
  simp only [e] at hj
  have v : value (draw 13.2 155 16) [1, k] = (do let v ← draw 13.2 155 16; let x ← draw 13.2 155 16; pure (v + k * x)) := by
    rw [show [1, k] = [1] ++ [k] from rfl, value_snoc, value_one]
  have G0 : 0 ≤ G := zero_le_one.trans hp.one_le
  rw [v]
  refine (hj ?_).mono (mul_le_mul_of_nonneg_left (J_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by positivity))
  rw [← e, le_div_iff₀ (sqrt_pos.2 (by positivity))]
  have : √((13.2 : ℝ) ^ 2 + k ^ 2 * 13.2 ^ 2) ≤ 13.2 * 6.0828 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  nlinarith

/-- The factor of a chain of at most `m + 1` draws. -/
def factor (m : ℕ) : ℝ := (1 + 2 ^ (-104.04 : ℝ)) ^ (m + 1) * (1 + 2 ^ (-130 : ℝ)) * (1 + 2 ^ (-104.61 : ℝ)) ^ (m - 1)
theorem factor_mono {m n : ℕ} (h : m ≤ n) : factor m ≤ factor n := by
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  unfold factor
  gcongr <;> exact one _
theorem long_near : ∀ i, Near (value (draw 13.2 155 16) (chain (i + 2))) (spread 13.2 (chain (i + 2)))
    ((1 + 2 ^ (-104.04 : ℝ)) ^ (i + 2) * (1 + 2 ^ (-130 : ℝ)) * (1 + 2 ^ (-104.61 : ℝ)) ^ i)
  | 0 => by
    have := first_sum ((draw_near 13.2 155 16 (by norm_num)).mono constants.1) (k := 6) le_rfl
    exact this.mono (le_of_eq (by ring))
  | i + 1 => by
    have := near_snoc (by norm_num) ((draw_near 13.2 155 16 (by norm_num)).mono constants.1) (long_near i) (chain_norm (i + 1)).1
      (chain_norm (i + 1)).2
    rw [← chain_succ] at this
    refine this.mono ((mul_le_mul_of_nonneg_left constants.2.2 (by positivity)).trans_eq (by ring))
theorem wide_near {d : ℕ × ℕ} (h1 : 1 ≤ d.1) (hl : d.2 ≤ w (d.1 + 1)) : Near (Moulin.Sampler.wide d) (width d) (factor d.1) := by
  obtain ⟨i, last⟩ := d
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  have hp := (draw_near 13.2 155 16 (by norm_num)).mono constants.1
  simp only [Moulin.Sampler.wide, width, factor] at *
  by_cases h0 : last = 0
  · have e : weights i last = chain i := by simp [weights, h0, chain]
    rw [e]
    rcases i with _ | _ | i
    · omega
    · have := chain_near (by norm_num) hp 0
      refine this.mono ?_
      simp only [zero_add, pow_one, pow_zero, mul_one, Nat.reduceAdd, tsub_self]
      nlinarith [one (-104.04), one (-130), mul_le_mul (one (-104.04)) (one (-130)) zero_le_one (zero_le_one.trans (one _))]
    · refine (long_near i).mono (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one _) (by omega)) (by positivity))
        (pow_le_pow_right₀ (one _) (by omega)) (by positivity) (by positivity))
  · have e : weights i last = chain i ++ [last] := by simp [weights, h0, chain]
    rw [e]
    rcases i with _ | _ | i
    · omega
    · refine (first_sum hp (k := last) hl).mono (le_of_eq (by rw [show 0 + 1 - 1 = 0 from rfl]; ring))
    · have hl' : (last : ℝ) ^ 2 ≤ w (i + 3) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
      have := near_snoc (k := last) (by norm_num) hp (long_near i) (chain_norm (i + 1)).1 (by linarith [(chain_norm (i + 1)).2])
      refine this.mono ((mul_le_mul_of_nonneg_left constants.2.2 (by positivity)).trans_eq ?_)
      rw [show i + 1 + 1 - 1 = i + 1 from rfl]; ring

/-! ## The rounding of one coefficient -/
/-- A wide Gaussian, divided by `2^17` and rounded, against a uniform move and a Gaussian at the width divided by `2^17`. -/
theorem rounded {e : PMF ℤ} {s F : ℝ} (hs : 3 ≤ s) (h : Near e (2 ^ 17 * s) F) (c : ℤ) :
    RatioLe (.ofReal F * ripple) (e.map fun x => (c + x + 2 ^ 16) / 2 ^ 17)
      ((interval (-2 ^ 16) (2 ^ 17 - 1)).bind fun u => gauss s (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)) := by
  intro y
  have s0 : 0 < s := by linarith
  have F0 : 0 ≤ F := zero_le_one.trans h.one_le
  have d0 := delta_nonneg 3
  have d1 := delta_lt_one (a := 3) (by norm_num)
  have pt (v : Fin (2 ^ 17 - 1 + 1)) : e (2 ^ 17 * y + (-2 ^ 16 + v.val) - c) ≤
      (Fintype.card (Fin (2 ^ 17 - 1 + 1)) : ℝ≥0∞)⁻¹ * (.ofReal F * ripple *
        gauss s (c / 2 ^ 17 + -((-2 ^ 16 + v.val : ℤ) : ℝ) / 2 ^ 17) y) := by
    refine (h _).trans ?_
    set u : ℤ := -2 ^ 16 + v.val
    have t1 := le_theta_zero (s := 2 ^ 17 * s) (by positivity)
    have t2 := (theta_mem (a := 3) (by norm_num) hs (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)).2
    have p2 := theta_pos s0 (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)
    have r : rho (2 ^ 17 * s) (((2 ^ 17 * y + u - c : ℤ) : ℝ) - 0) = rho s (y - (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)) := by
      unfold rho; congr 1; push_cast; field_simp; ring
    have rp := rho_pos s (y - (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17))
    have c1 : (Fintype.card (Fin (2 ^ 17 - 1 + 1)) : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 17) := by
      rw [Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [gauss_apply (by positivity), gauss_apply s0.ne', r, c1, ripple, mul_left_comm, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (p := 1 / 2 ^ 17) (by norm_num), ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have sp : 0 < s * √(2 * π) := by positivity
    calc rho s _ / theta (2 ^ 17 * s) 0 ≤ rho s (y - (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)) / (2 ^ 17 * s * √(2 * π)) := by gcongr
      _ = (1 + Gauss.delta 3) * (1 / 2 ^ 17 * (rho s (y - (c / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)) / (s * √(2 * π) * (1 + Gauss.delta 3)))) := by
          field_simp
      _ ≤ _ := by
          have : 1 + Gauss.delta 3 ≤ (1 + Gauss.delta 3) / (1 - Gauss.delta 3) := le_div_self (by linarith) (by linarith) (by linarith)
          gcongr
  have sum : (e.map fun x => (c + x + 2 ^ 16) / 2 ^ 17) y ≤ ∑ v : Fin (2 ^ 17 - 1 + 1), e (2 ^ 17 * y + (-2 ^ 16 + v.val) - c) := by
    rw [PMF.map_apply]
    calc _ ≤ ∑' x, ∑ v : Fin (2 ^ 17 - 1 + 1), if x = 2 ^ 17 * y + (-2 ^ 16 + v.val) - c then e x else 0 := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          split_ifs with hx
          · have lt : ((c + x + 2 ^ 16) % 2 ^ 17).toNat < 2 ^ 17 - 1 + 1 := by omega
            refine le_trans (le_of_eq (if_pos ?_).symm) (single_le_sum (f := fun v : Fin (2 ^ 17 - 1 + 1) =>
              if x = 2 ^ 17 * y + (-2 ^ 16 + v.val) - c then e x else 0) (fun _ _ => zero_le) (mem_univ ⟨_, lt⟩))
            show x = 2 ^ 17 * y + (-2 ^ 16 + (((c + x + 2 ^ 16) % 2 ^ 17).toNat : ℤ)) - c
            omega
          · exact zero_le
      _ = _ := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact sum_congr rfl fun v _ => tsum_ite_eq _ _
  refine sum.trans ((sum_le_sum fun v _ => pt v).trans_eq ?_)
  simp only [interval, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Function.comp,
    mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-! ## All coefficients -/
theorem factor_le_exp (m : ℕ) : factor m ≤ exp ((m + 1) * (0.9727 / 2 ^ 104) + 1 / 2 ^ 130 + (m - 1 : ℕ) * (0.656 / 2 ^ 104)) := by
  have root {x y : ℝ} (n : ℕ) (hn : n ≠ 0) (hy : 0 ≤ y) (h : x ^ n ≤ y ^ n) : x ≤ y := le_of_pow_le_pow_left₀ hn hy h
  have pw (e : ℝ) (n : ℕ) (m : ℕ) (h : e * n = -m) : ((2 : ℝ) ^ e) ^ n = 1 / 2 ^ m := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), h, rpow_neg (by norm_num), rpow_natCast, one_div]
  have a : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 0.9727 / 2 ^ 104 := root 25 (by norm_num) (by norm_num) (by
    rw [pw _ 25 2601 (by norm_num), div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      show 2601 = 1 + 104 * 25 from rfl, pow_add (2 : ℝ), one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have b : (2 : ℝ) ^ (-104.61 : ℝ) ≤ 0.656 / 2 ^ 104 := root 100 (by norm_num) (by norm_num) (by
    rw [pw _ 100 10461 (by norm_num), div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      show 10461 = 61 + 104 * 100 from rfl, pow_add (2 : ℝ), one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have c : (2 : ℝ) ^ (-130 : ℝ) = 1 / 2 ^ 130 := by rw [rpow_neg (by norm_num), one_div]; norm_num
  have one (x : ℝ) : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  rw [exp_add, exp_add, show ((m : ℝ) + 1) = (m + 1 : ℕ) by push_cast; rfl, exp_nat_mul, exp_nat_mul, factor, c]
  gcongr
  exacts [(one _).trans (exp_le_exp.2 a), one _, (one _).trans (exp_le_exp.2 b)]

theorem total_le : (ENNReal.ofReal (factor 11) * ripple) ^ 1280 * .ofReal (factor 3) ^ 1536 ≤ .ofReal (exp (bits 89)) := by
  have p (m : ℕ) : 0 ≤ factor m := by unfold factor; positivity
  have e89 : bits 89 = 1 / 2 ^ 89 := by exact_mod_cast bits_nat 89
  have e200 : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  have r : ripple ^ 1280 ≤ .ofReal (exp (1 / 2 ^ 200)) := (ripple_pow_le (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (by rw [e200]; linarith [add_one_le_exp (1 / 2 ^ 200 : ℝ)]))
  rw [mul_pow]
  refine (mul_le_mul_left (mul_le_mul_right r _) _).trans ?_
  rw [← ENNReal.ofReal_pow (p _), ← ENNReal.ofReal_pow (p _), ← ENNReal.ofReal_mul (pow_nonneg (p _) _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (p _) _) (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p _) (factor_le_exp 11) _) (exp_pos _).le)
    (pow_le_pow_left₀ (p _) (factor_le_exp 3) _) (pow_nonneg (p _) _) (by positivity)).trans ?_)
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, e89]
  exact exp_le_exp.2 (by norm_num)

theorem _root_.MoulinCores.noise : Noise := by
  intro p d ok fit dev a
  have w1 : 75 ≤ width d.first / 2 ^ 17 := (congrArg Prod.fst dev ▸ ok.dev_ge.1 :)
  have n1 := (wide_near fit.1.1 fit.1.2.2).mono (factor_mono fit.1.2.1)
  have n2 := (wide_near fit.2.1 fit.2.2.2).mono (factor_mono fit.2.2.1)
  rw [show width d.first = 2 ^ 17 * (width d.first / 2 ^ 17) by ring] at n1
  have left : d.draw a = indep₂ (fun i => (Moulin.Sampler.wide d.first).map fun x => ((q * (a i).val : ℤ) + x + 2 ^ 16) / 2 ^ 17)
      fun _ => Moulin.Sampler.wide d.second := by
    refine ext_mean fun φ => ?_
    simp only [Chains.draw, indep₂, mean_bind', mean_pure', Ladder.each_map, mean_map]
  have right : roundings.bind (p.noise a) = indep₂ (fun i => (interval (-2 ^ 16) (2 ^ 17 - 1)).bind fun u =>
      gauss (width d.first / 2 ^ 17) (((q * (a i).val : ℤ) : ℝ) / 2 ^ 17 + -(u : ℝ) / 2 ^ 17)) fun _ => gauss (width d.second) := by
    refine ext_mean fun φ => ?_
    simp only [roundings, Profile.noise, dev, Chains.dev, indep₂, Ladder.boxInt_eq, PMF.monad_map_eq_map, mean_bind, mean_bind', mean_pure',
      ← each_bind, mean_map]
    push_cast; rfl
  rw [left, right]
  exact (ratioLe_indep₂ (fun i => rounded (by linarith) n1 _) fun _ => n2).mono total_le

end MoulinCores.Sampled
