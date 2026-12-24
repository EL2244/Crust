import Graupel.Adaptive.Statement.Simulator
import Graupel.Adaptive.Proof.Shift
import Graupel.LockHides.Proof.Standard
import Common.Tools.GaussConv
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal

/-! ## A Gaussian centre on a fine grid -/
theorem mix_band {a b c k d₁ d₂ d₃ : ℝ} (E : PMF ℤ) (T : ℤ → ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h2 : c ^ 2 = a ^ 2 + k ^ 2 * b ^ 2) (hE : ∀ j, E j = .ofReal (rho b (j - 0) / T j))
    (hT : ∀ j, b * √(2 * π) * (1 - d₁) ≤ T j ∧ T j ≤ b * √(2 * π) * (1 + d₁)) (e2 : delta a ≤ d₂) (e3 : delta c ≤ d₃)
    (e4 : delta (a * b / c) ≤ d₃) (l1 : d₁ < 1) (l2 : d₂ < 1) (l3 : d₃ < 1) (u : ℝ) :
    RatioLe (.ofReal ((1 + d₃) ^ 2 / ((1 - d₁) * (1 - d₂)))) (E.bind fun j => gauss a (u + k * j)) (gauss c u) ∧
    RatioLe (.ofReal ((1 + d₁) * (1 + d₂) / (1 - d₃) ^ 2)) (gauss c u) (E.bind fun j => gauss a (u + k * j)) := by
  have hw : 0 < a * b / c := by positivity
  have q : 0 < √(2 * π) := by positivity
  have m1 : 0 < 1 - d₁ := by linarith
  have m2 : 0 < 1 - d₂ := by linarith
  have m3 : 0 < 1 - d₃ := by linarith
  have p2 : 0 ≤ d₂ := (delta_nonneg _).trans e2
  have p3 : 0 ≤ d₃ := (delta_nonneg _).trans e3
  have T0 (j) : 0 < T j := lt_of_lt_of_le (by positivity) (hT j).1
  have p1 : 0 < 1 + d₁ := pos_of_mul_pos_right ((T0 0).trans_le (hT 0).2) (by positivity : 0 ≤ b * √(2 * π))
  have band {s d : ℝ} (hs : 0 < s) (h : delta s ≤ d) (v : ℝ) :
      s * √(2 * π) * (1 - d) ≤ theta s v ∧ theta s v ≤ s * √(2 * π) * (1 + d) :=
    ⟨le_trans (by gcongr) (theta_mem hs le_rfl v).1, (theta_mem hs le_rfl v).2.trans (by gcongr)⟩
  have term (z j : ℤ) : E j * gauss a (u + k * j) z = .ofReal (rho c (z - u) / (T j * theta a (u + k * j)) *
      rho (a * b / c) (j - k * b ^ 2 * (z - u) / c ^ 2)) := by
    rw [hE, gauss_apply ha.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) (T0 j)).le, div_mul_div_comm,
      div_mul_eq_mul_div, rho, rho, rho, rho, ← exp_add, ← exp_add]
    congr 3
    have h3 : a ^ 2 + k ^ 2 * b ^ 2 ≠ 0 := by rw [← h2]; positivity
    rw [div_pow, h2]; field_simp; ring
  have sum (K : ℝ) (hK : 0 ≤ K) (μ : ℝ) : ∑' j : ℤ, ENNReal.ofReal (K * rho (a * b / c) (j - μ)) = .ofReal (K * theta (a * b / c) μ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg hK (rho_pos _ _).le) ((summable_rho hw _).mul_left _), tsum_mul_left]
    rfl
  refine ⟨fun z => ?_, fun z => ?_⟩
  all_goals
    have r := rho_pos c (z - u)
    have tc := band hc e3 u
    have tc0 := theta_pos hc u
    have tw := band hw e4 (k * b ^ 2 * (z - u) / c ^ 2)
    rw [PMF.bind_apply, gauss_apply hc.ne']
    simp only [term]
  · refine (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (c := rho c (z - u) / (b * √(2 * π) * (1 - d₁) * (a * √(2 * π) * (1 - d₂)))) ?_ (rho_pos _ _).le)).trans ?_
    · have := (hT j).1
      have := (band ha e2 (u + k * j)).1
      have := T0 j
      gcongr
    rw [sum _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left tw.2 (by positivity)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left r.le tc0 tc.2) (by positivity))))
    field_simp
  · refine le_trans ?_ (mul_le_mul_right (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (b := rho c (z - u) / (b * √(2 * π) * (1 + d₁) * (a * √(2 * π) * (1 + d₂)))) ?_ (rho_pos _ _).le)) _)
    · rw [sum _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_left r.le (by positivity) tc.1).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tw.1 (by positivity)) (by positivity))))
      field_simp
    · have := (hT j).2
      have := (band ha e2 (u + k * j)).2
      have := T0 j
      have := theta_pos ha (u + k * j)
      gcongr

/-! ## The protocol's widths -/
def least : NoiseDraw → ℝ | .wide => 62214614 | .narrow => 1729332 | .place => 18.0705 | .two => 4.0068 | .blind => 1
theorem deviation_sq (d : NoiseDraw) :
    d.deviation ^ 2 = 13.2 ^ 2 * ((d.weights.map (· ^ 2)).sum : ℕ) / (2 ^ d.bits) ^ 2 := by
  have e : (d.weights.map fun k : ℕ => (k : ℝ) ^ 2).sum = ((d.weights.map (· ^ 2)).sum : ℕ) := by
    rw [Nat.cast_list_sum, List.map_map]; simp [comp_def]
  rw [NoiseDraw.deviation, chainDeviation, e, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
theorem deviation_nonneg (d : NoiseDraw) : 0 ≤ d.deviation := by unfold NoiseDraw.deviation chainDeviation; positivity
theorem least_le {d : NoiseDraw} (h : d ≠ .blind) : least d ≤ d.deviation ^ 2 := by
  rw [deviation_sq]
  cases d
  · rw [show (NoiseDraw.wide.weights.map (· ^ 2)).sum = 27626392424397350572357726963685 by decide +kernel]
    norm_num [least, NoiseDraw.bits]
  · rw [show (NoiseDraw.narrow.weights.map (· ^ 2)).sum = 12286555141658130066279205636069 by decide +kernel]
    norm_num [least, NoiseDraw.bits]
  · rw [show (NoiseDraw.place.weights.map (· ^ 2)).sum = 33656011499494161210055455082469 by decide +kernel]
    norm_num [least, NoiseDraw.bits]
  · rw [show (NoiseDraw.two.weights.map (· ^ 2)).sum = 29850970674993178926351453194213 by decide +kernel]
    norm_num [least, NoiseDraw.bits]
  · exact absurd rfl h

theorem delta_le_pow {s : ℝ} (k : ℕ) (f d : ℝ) (hs : 0 < s) (f0 : 0 ≤ f) (hd : 1 ≤ d * (1 + 0.693 * f)) (h7 : 11 ≤ k)
    (hk : (k + f + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * s ^ 2) : delta s ≤ d / 2 ^ k := by
  have h1 := pi_sq_gt
  have h2 := log_two_lt_d9
  have h3 := log_two_gt_d9
  have k0 : (11 : ℝ) ≤ k := by exact_mod_cast h7
  have := delta_le_rpow (k := k + f) hs (by nlinarith) (by nlinarith)
  refine this.trans ?_
  rw [neg_add, rpow_add two_pos, rpow_neg (by norm_num), rpow_natCast, mul_comm, ← div_eq_mul_inv]
  gcongr
  rw [rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity), rpow_def_of_pos two_pos]
  have d0 : 0 < d := pos_of_mul_pos_right (by linarith) (by positivity : 0 ≤ 1 + 0.693 * f)
  nlinarith [add_one_le_exp (log 2 * f), mul_le_mul_of_nonneg_right h3.le f0]
theorem delta_wide {s : ℝ} (h : 3 ≤ s) : delta s ≤ 1 / 2 ^ 255 :=
  delta_le_pow 255 0 1 (by linarith) le_rfl (by norm_num) (by norm_num) (by push_cast; nlinarith)

/-! ## The lock's error -/
theorem lockError_eq (G : ℕ) [NeZero G] : lockError G = (Lock.errorLaw G).map fun j : ℤ => (2 ^ 11 / 769 / G * j : ℝ) := by
  have G0 : (G : ℝ) ≠ 0 := NeZero.ne _
  rw [lockError, Lock.errorLaw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun w => ?_)
  simp only [comp, gridPoint]; push_cast; field_simp; ring

theorem lock_link {σ : ℝ} (h0 : 0 ≤ σ) (hσ : 18.0705 ≤ σ ^ 2) :
    1.375 ≤ σ * left σ (2 ^ 11 * 1.5 / 769) 1 / left σ (2 ^ 11 * 1.5 / 769) 2 := by
  have h1 : 2 ^ 11 * 1.5 / 769 < σ := lt_of_pow_lt_pow_left₀ 2 h0 (by norm_num at hσ ⊢; linarith)
  have p1 := left_pos (by norm_num) h1 (le_refl 1)
  have p2 := left_pos (by norm_num) h1 (by norm_num : 1 ≤ 2)
  rw [le_div_iff₀ p2]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, left_sq (by norm_num) h1 (le_refl 1), left_sq (by norm_num) h1 (by norm_num : 1 ≤ 2)]
  push_cast
  nlinarith

theorem lockSmooth_holds : LockSmooth := by
  intro N G _ x hG ⟨nb, hσ, _, h⟩
  rw [if_pos rfl] at h
  have s2 : 18.0705 ≤ x.σ ^ 2 := hσ ▸ least_le nb
  have s0 : 0 ≤ x.σ := hσ ▸ deviation_nonneg _
  have h1 : 2 ^ 11 * 1.5 / 769 < x.σ := lt_of_pow_lt_pow_left₀ 2 s0 (by norm_num at s2 ⊢; linarith)
  rw [Value.Smooth, h.1, h.2]
  refine ⟨by norm_num, h1, le_trans (by norm_num) (lock_link s0 s2), fun m u hm => ?_⟩
  have G8 : (8 : ℝ) ≤ G := by exact_mod_cast hG
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have pa := left_pos (by norm_num) h1 hm
  have pc := left_pos (σ := x.σ) le_rfl (by linarith) hm
  have qa := left_sq (by norm_num) h1 hm
  have qc := left_sq (σ := x.σ) le_rfl (by linarith) hm
  have ms : 18.0705 ≤ m * x.σ ^ 2 := by nlinarith
  have G0 : (0 : ℤ) < G := by exact_mod_cast (by omega : 0 < G)
  let r (j : ℤ) : Fin G := ⟨(j % G).toNat, by have := Int.emod_lt_of_pos j G0; have := Int.emod_nonneg j G0.ne'; omega⟩
  have t := mix_band (k := 2 ^ 11 / 769 / G) (b := 1.5 * G) (d₁ := 1 / 2 ^ 63) (d₂ := 0.92 / 2 ^ 59) (d₃ := 1 / 2 ^ 255)
    (Lock.errorLaw G) (fun j => G * theta 1.5 (-gridPoint (r j))) pa (by positivity) pc
    (by rw [qa, qc]; field_simp; ring)
    (fun j => by
      have := Lock.errorLaw_apply G (r j) (j / G)
      rwa [show (G : ℤ) * (j / G) + (r j).val = j by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg j G0.ne')]; exact Int.mul_ediv_add_emod j G] at this)
    (fun j => by
      have s := theta_mem (a := 1.5) (s := 1.5) (by norm_num) le_rfl (-gridPoint (r j))
      have d := Lock.delta_small
      have q : 0 < √(2 * π) := by positivity
      have e (y : ℝ) : 1.5 * G * √(2 * π) * y = G * (1.5 * √(2 * π) * y) := by ring
      rw [e, e]
      exact ⟨mul_le_mul_of_nonneg_left (le_trans (by gcongr) s.1) (by positivity),
        mul_le_mul_of_nonneg_left (s.2.trans (by gcongr)) (by positivity)⟩)
    (delta_le_pow 59 0.14 _ pa (by norm_num) (by norm_num) (by norm_num) (by rw [qa]; push_cast; linarith))
    (delta_wide (le_sqrt_of_sq_le (by linarith)))
    (delta_wide (by
      rw [le_div_iff₀ pc]
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, qa, qc]
      have : 144 ≤ (1.5 * G : ℝ) ^ 2 := by nlinarith
      nlinarith))
    (by norm_num) (by norm_num) (by norm_num) u
  rw [lockError_eq, PMF.bind_map]
  refine ⟨t.1.mono (ENNReal.ofReal_le_ofReal ?_), t.2.mono (ENNReal.ofReal_le_ofReal ?_)⟩ <;> norm_num

end Graupel.Adaptive
