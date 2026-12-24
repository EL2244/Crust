import MoulinTables.Statement.Sampled
import MoulinCores.Proof.Sampled.Chains
import MoulinCores.Proof.Sampled.Exist
import Common.Ladder.Proof.LowPart

/-! # The chains and the rounding lie under a move followed by an exact draw -/
noncomputable section
namespace MoulinTables.Sampled
open Common Common.Gauss Moulin.Sampler Shared.Games.Engine Real Classical
open MoulinCores (width Picked bits ripple ripple_pow_le)
open MoulinCores.Sampled (factor factor_mono factor_le_exp wide_near)
open Finset hiding image
open scoped ENNReal

/-- A wide Gaussian, divided by `2 M` and rounded, against a uniform move and a Gaussian at the width divided by `2 M`. -/
theorem round_ratio {e : PMF ℤ} {s F : ℝ} {M : ℕ} (hM : 0 < M) (hs : 3 ≤ s) (h : Near e (2 * M * s) F) (c : ℤ) :
    RatioLe (.ofReal F * ripple) (e.map fun x => (c + x + M) / (2 * M))
      ((interval (-M) (2 * M - 1)).bind fun u => gauss s (c / (2 * M) + -(u : ℝ) / (2 * M))) := by
  intro y
  have s0 : 0 < s := by linarith
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have F0 : 0 ≤ F := zero_le_one.trans h.one_le
  have d0 := delta_nonneg 3
  have d1 := delta_lt_one (a := 3) (by norm_num)
  have pt (v : Fin (2 * M - 1 + 1)) : e (2 * M * y + (-M + v.val) - c) ≤
      (Fintype.card (Fin (2 * M - 1 + 1)) : ℝ≥0∞)⁻¹ * (.ofReal F * ripple *
        gauss s (c / (2 * M) + -((-M + v.val : ℤ) : ℝ) / (2 * M)) y) := by
    refine (h _).trans ?_
    set u : ℤ := -M + v.val
    have t1 := le_theta_zero (s := 2 * M * s) (by positivity)
    have t2 := (theta_mem (a := 3) (by norm_num) hs (c / (2 * M) + -(u : ℝ) / (2 * M))).2
    have p2 := theta_pos s0 (c / (2 * M) + -(u : ℝ) / (2 * M))
    have r : rho (2 * M * s) (((2 * M * y + u - c : ℤ) : ℝ) - 0) = rho s (y - (c / (2 * M) + -(u : ℝ) / (2 * M))) := by
      unfold rho; congr 1; push_cast; field_simp; ring
    have rp := rho_pos s (y - (c / (2 * M) + -(u : ℝ) / (2 * M)))
    have c1 : (Fintype.card (Fin (2 * M - 1 + 1)) : ℝ≥0∞)⁻¹ = .ofReal (1 / (2 * M)) := by
      rw [Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), show 2 * M - 1 + 1 = 2 * M by omega,
        ← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [gauss_apply (by positivity), gauss_apply s0.ne', r, c1, ripple, mul_left_comm, mul_assoc (ENNReal.ofReal F)]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (p := 1 / (2 * M)) (by positivity), ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have sp : 0 < s * √(2 * π) := by positivity
    clear_value u
    generalize (c : ℝ) / (2 * M) + -(u : ℝ) / (2 * M) = z at *
    have a : rho s (y - z) / theta (2 * M * s) 0 ≤ rho s (y - z) / (2 * M * s * √(2 * π)) := div_le_div_of_nonneg_left rp.le (by positivity) t1
    have b : rho s (y - z) / (2 * M * s * √(2 * π)) =
        (1 + Gauss.delta 3) * (1 / (2 * M) * (rho s (y - z) / (s * √(2 * π) * (1 + Gauss.delta 3)))) := by field_simp
    have : 1 + Gauss.delta 3 ≤ (1 + Gauss.delta 3) / (1 - Gauss.delta 3) := le_div_self (by linarith) (by linarith) (by linarith)
    refine (a.trans_eq b).trans ?_
    gcongr
  have sum : (e.map fun x => (c + x + M) / (2 * M)) y ≤ ∑ v : Fin (2 * M - 1 + 1), e (2 * M * y + (-M + v.val) - c) := by
    rw [PMF.map_apply]
    calc _ ≤ ∑' x, ∑ v : Fin (2 * M - 1 + 1), if x = 2 * M * y + (-M + v.val) - c then e x else 0 := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          split_ifs with hx
          · have pos : (0 : ℤ) < 2 * M := by omega
            have a := Int.emod_nonneg (c + x + M) pos.ne'
            have b := Int.emod_lt_of_pos (c + x + M) pos
            have d := Int.mul_ediv_add_emod (c + x + M) (2 * M)
            have lt : ((c + x + M) % (2 * M)).toNat < 2 * M - 1 + 1 := by omega
            refine le_trans (le_of_eq (if_pos ?_).symm) (single_le_sum (f := fun v : Fin (2 * M - 1 + 1) =>
              if x = 2 * M * y + (-M + v.val) - c then e x else 0) (fun _ _ => zero_le) (mem_univ ⟨_, lt⟩))
            show x = 2 * M * y + (-M + (((c + x + M) % (2 * M)).toNat : ℤ)) - c
            rw [hx, Int.toNat_of_nonneg a]; linarith
          · exact zero_le
      _ = _ := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact sum_congr rfl fun v _ => tsum_ite_eq _ _
  refine sum.trans ((sum_le_sum fun v _ => pt v).trans_eq ?_)
  simp only [interval, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Function.comp,
    mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- One place, on the ring `2^(k + 1)`. -/
theorem place {k m : ℕ} {d : ℕ × ℕ} (h1 : 1 ≤ d.1) (h2 : d.1 ≤ m) (h3 : d.2 ≤ w (d.1 + 1)) (hs : 3 ≤ width d / 2 ^ (k + 1)) (a : Option ℕ) :
    RatioLe (.ofReal (factor m) * ripple) (a.elim (pure 0) (rounded (k + 1) d)) ((interval (-2 ^ k) (2 ^ (k + 1) - 1)).bind fun u =>
      a.elim (pure 0) fun a => gauss (width d / 2 ^ (k + 1)) (q * a / 2 ^ (k + 1) + -(u : ℝ) / 2 ^ (k + 1))) := by
  have n := (wide_near h1 h3).mono (factor_mono h2)
  cases a with
  | none => exact .of_eq (PMF.bind_const _ _).symm (one_le_mul (ENNReal.one_le_ofReal.2 n.one_le) MoulinCores.one_le_ripple)
  | some a =>
    rw [show width d = 2 * (2 ^ k : ℕ) * (width d / 2 ^ (k + 1)) by push_cast; field_simp; ring] at n
    have := round_ratio (by positivity) hs n (q * a)
    rw [show 2 * 2 ^ k - 1 = 2 ^ (k + 1) - 1 by rw [pow_succ, mul_comm]] at this
    simpa only [Option.elim_some, rounded, PMF.monad_map_eq_map, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      pow_succ'] using this

theorem total_le : (ENNReal.ofReal (factor 11) * ripple) ^ 1280 * (.ofReal (factor 10) * ripple) ^ 1536 ≤ .ofReal (exp (bits 88.4)) := by
  have p (m : ℕ) : 0 ≤ factor m := by unfold factor; positivity
  have e200 : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast MoulinCores.bits_nat 200
  have e88 : 49000 / 2 ^ 104 ≤ bits 88.4 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (rpow_pos_of_pos two_pos _).le ?_
    rw [bits, ← rpow_natCast (2 ^ _), ← rpow_mul (by norm_num), show -(88.4 : ℝ) * (5 : ℕ) = -(442 : ℕ) by norm_num, rpow_neg (by norm_num),
      rpow_natCast, div_pow, ← pow_mul, div_le_iff₀ (by positivity), show 104 * 5 = 442 + 78 from rfl, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity)]
    norm_num
  have r : ripple ^ (1280 + 1536) ≤ .ofReal (exp (1 / 2 ^ 200)) := (ripple_pow_le (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (by rw [e200]; linarith [add_one_le_exp (1 / 2 ^ 200 : ℝ)]))
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add]
  refine (mul_le_mul_right r _).trans ?_
  rw [← ENNReal.ofReal_pow (p _), ← ENNReal.ofReal_pow (p _), ← ENNReal.ofReal_mul (pow_nonneg (p _) _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (p _) _) (pow_nonneg (p _) _))]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (p _) (factor_le_exp 11) _)
    (pow_le_pow_left₀ (p _) (factor_le_exp 10) _) (pow_nonneg (p _) _) (by positivity)) (exp_pos _).le).trans ?_)
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  exact exp_le_exp.2 (le_trans (by norm_num) e88)

theorem _root_.MoulinTables.chainNoise : Noise := by
  intro r d fit w1 w2 a
  obtain ⟨k, hk⟩ : ∃ k, r.n = k + 2 := by cases r <;> exact ⟨_, rfl⟩
  rw [hk] at w1 w2 ⊢
  have right : (roundings (k + 2)).bind (exactNoise (k + 2) (devs (k + 2) d) a) = indep₂
      (fun i => (interval (-2 ^ (k + 1)) (2 ^ (k + 2) - 1)).bind fun u => (a.1 i).elim (pure 0) fun a =>
        gauss (width d.first / 2 ^ (k + 2)) (q * a / 2 ^ (k + 2) + -(u : ℝ) / 2 ^ (k + 2)))
      fun i => (interval (-2 ^ k) (2 ^ (k + 1) - 1)).bind fun u => (a.2 i).elim (pure 0) fun a =>
        gauss (width d.second / 2 ^ (k + 1)) (q * a / 2 ^ (k + 1) + -(u : ℝ) / 2 ^ (k + 1)) := by
    refine ext_mean fun φ => ?_
    simp only [roundings, exactNoise, devs, indep₂, Ladder.boxInt_eq, mean_bind, mean_bind', mean_pure', Ladder.each_bind]
    exact mean_congr _ fun u _ => mean_comm _ _ _
  rw [right]
  exact (ratioLe_indep₂ (fun i => place fit.1.1 fit.1.2.1 fit.1.2.2 w1 _) fun i => place fit.2.1 fit.2.2.1 fit.2.2.2 w2 _).mono total_le

open MoulinCores.ChainRows in
theorem _root_.MoulinTables.chainsExist : ChainsExist := by
  intro r h₁ h₂ a1 a2 b1 b2
  obtain ⟨-, -, -, -, s11, s12⟩ := MoulinCores.ChainRows.values
  have root (n : ℕ) (V : ℝ) : 2 ^ n * √V = √((2 ^ n) ^ 2 * V) := by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have low {V : ℝ} {h : ℕ} (x : 1 ≤ h) (y : h ≤ 256) (hV : 1200 ^ 2 ≤ V) : 5625 ≤ V / h ∧ V / h ≤ V := by
    have x' : (1 : ℝ) ≤ h := by exact_mod_cast x
    have y' : (h : ℝ) ≤ 256 := by exact_mod_cast y
    exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, div_le_self (by linarith) x'⟩
  have v : (0 ≤ r.smooth₁ ∧ (2 ^ r.n) ^ 2 * (r.smooth₁ + 32 * 1183 ^ 2) ≤ 3 * 10 ^ 20 ∧ (1 : ℝ) ≤ (2 ^ r.n) ^ 2) ∧
      0 ≤ r.smooth₂ ∧ (2 ^ (r.n - 1)) ^ 2 * (r.smooth₂ + 1200 ^ 2) ≤ 10 ^ 18 ∧ (1 : ℝ) ≤ (2 ^ (r.n - 1)) ^ 2 := by
    cases r <;> norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n]
  obtain ⟨x, y⟩ := low a1 a2 (V := r.smooth₁ + 32 * 1183 ^ 2) (by linarith [v.1.1])
  obtain ⟨x', y'⟩ := low b1 b2 (V := r.smooth₂ + 1200 ^ 2) (by linarith [v.2.1])
  obtain ⟨d, pd, d1, d2⟩ := picked_between (W := 2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / h₁)) (n := 11)
    (by rw [root, width_eq, squares_one]; exact sqrt_lt_sqrt (by positivity) (by nlinarith [v.1.2.2]))
    (by rw [root, width_eq, s12]
        exact sqrt_le_sqrt (((mul_le_mul_of_nonneg_left y (by positivity)).trans v.1.2.1).trans (by norm_num)))
  obtain ⟨e, pe, e1, e2⟩ := picked_between (W := 2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / h₂)) (n := 10)
    (by rw [root, width_eq, squares_one]; exact sqrt_lt_sqrt (by positivity) (by nlinarith [v.2.2.2]))
    (by rw [root, width_eq, s11]
        exact sqrt_le_sqrt (((mul_le_mul_of_nonneg_left y' (by positivity)).trans v.2.2.1).trans (by norm_num)))
  exact ⟨⟨d, e⟩, ⟨⟨d1, d2, (Picked.le pd).1⟩, e1, e2, (Picked.le pe).1⟩, pd, pe⟩

end MoulinTables.Sampled
