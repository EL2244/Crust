import Rime.Proof.Lemmas.Hints.RoundTheta
import Rime.Proof.Lemmas.Sampler.Analysis3
import Rime.Proof.Lemmas.Sampler.SDefs
open Rime.Lemmas.Hints

open scoped BigOperators
open Real

namespace Rime.Lemmas.Sampler.S.Asm

theorem gN_eq_rho {V : ℝ} (hV : 0 < V) (x : ℝ) :
    gN V x = rho (√V) x / (√V * √(2 * π)) := by
  unfold gN rho
  rw [Real.sq_sqrt hV.le, show 2 * π * V = V * (2 * π) by ring, Real.sqrt_mul hV.le]

theorem sum_gN_shift {V : ℝ} (hV : 0 < V) (θ : ℝ) :
    Summable (fun k : ℤ => gN V (k + θ)) ∧
      ∑' k : ℤ, gN V (k + θ) = Hints.theta (√V) (-θ) / (√V * √(2 * π)) := by
  have hs : 0 < √V := Real.sqrt_pos.2 hV
  have he : ∀ k : ℤ, gN V (k + θ) = rho (√V) ((k : ℝ) - -θ) / (√V * √(2 * π)) := by
    intro k; rw [gN_eq_rho hV]; congr 2; ring
  refine ⟨?_, ?_⟩
  · exact ((summable_rho hs (-θ)).div_const _).congr fun k => (he k).symm
  · unfold Hints.theta
    rw [← tsum_div_const]
    exact tsum_congr he

theorem delta_le_100 {s : ℝ} (hs : 2 ≤ s) : delta s ≤ 1 / 2 ^ 100 := by
  have h1 := delta_antitone (by norm_num : (0 : ℝ) < 2) hs
  have h2 := delta_two_le
  have h3 : (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ 1 / 2 ^ 100 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  linarith

theorem theta_gN_le {v : ℝ} (hv : 100 ≤ v) (θ : ℝ) :
    Summable (fun k : ℤ => gN v (k + θ)) ∧ ∑' k : ℤ, gN v (k + θ) ≤ 1 + 1 / 2 ^ 100 := by
  have hv0 : 0 < v := by linarith
  obtain ⟨hsum, heq⟩ := sum_gN_shift hv0 θ
  refine ⟨hsum, ?_⟩
  have hs : 0 < √v := Real.sqrt_pos.2 hv0
  have hs2 : 2 ≤ √v := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc : 0 < √v * √(2 * π) := by positivity
  have h := (abs_le.1 (theta_abs_sub_le hs (-θ))).2
  have hd := delta_le_100 hs2
  rw [heq, div_le_iff₀ hc]
  have : √v * √(2 * π) * delta √v ≤ √v * √(2 * π) * (1 / 2 ^ 100) :=
    mul_le_mul_of_nonneg_left hd hc.le
  nlinarith

theorem theta_zero_ge {s : ℝ} (hs : 0 < s) : s * √(2 * π) ≤ Hints.theta s 0 := by
  set t : ℝ := 1 / (2 * π * s) with ht
  have htp : 0 < t := by positivity
  have hterm : ∀ n : ℤ, rho t ((n : ℝ) - 0) = rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    intro n; unfold rho; congr 1; rw [ht]; field_simp; ring
  have hsum : Summable (fun n : ℤ => rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2)) :=
    (summable_rho htp 0).congr hterm
  have hge : 1 ≤ ∑' n : ℤ, rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    have := hsum.le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    simpa using this
  have hp := theta_poisson hs 0
  have hc : (∑' n : ℤ, Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * ((0 : ℝ) : ℂ)) * n))
      = ((∑' n : ℤ, rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [hc, ← Complex.ofReal_mul] at hp
  have hp' := Complex.ofReal_injective hp
  rw [hp']
  have hc0 : 0 < s * √(2 * π) := by positivity
  nlinarith

theorem theta_gN {V : ℝ} (hV : 496 ≤ V) :
    Summable (fun y : ℤ => gN V y) ∧ 1 ≤ ∑' y : ℤ, gN V y ∧ ∑' y : ℤ, gN V y ≤ 1 + 1 / 2 ^ 100 := by
  have hV0 : 0 < V := by linarith
  have e : ∀ y : ℤ, gN V y = gN V ((y : ℝ) + 0) := fun y => by rw [add_zero]
  obtain ⟨hsum, heq⟩ := sum_gN_shift hV0 0
  obtain ⟨-, hle⟩ := theta_gN_le (by linarith : (100 : ℝ) ≤ V) 0
  simp only [add_zero, neg_zero] at hsum heq hle
  refine ⟨hsum, ?_, hle⟩
  have hs : 0 < √V := Real.sqrt_pos.2 hV0
  have hc : 0 < √V * √(2 * π) := by positivity
  rw [heq, le_div_iff₀ hc, one_mul]
  exact theta_zero_ge hs

theorem gN_nonneg (v x : ℝ) : 0 ≤ gN v x := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem gN_even (v x : ℝ) : gN v (-x) = gN v x := by unfold gN; rw [neg_sq]

theorem gN_shift_le {v : ℝ} (hv : 0 < v) {a : ℝ} (_ha : 0 ≤ a) (k : ℕ) :
    gN v (a + k) ≤ gN v a * rexp (-a / v) ^ k := by
  unfold gN
  have hc : 0 < √(2 * π * v) := by positivity
  rw [← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hc.le
  apply Real.exp_le_exp.2
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have e : -(a + k) ^ 2 / (2 * v) - (-a ^ 2 / (2 * v) + k * (-a / v)) = -(k : ℝ) ^ 2 / (2 * v) := by
    field_simp; ring
  have : -(k : ℝ) ^ 2 / (2 * v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  linarith

theorem zeta_tail {v : ℝ} (hv : 0 < v) {k0 : ℕ} (hk0 : 0 < k0) :
    Summable (fun k : ℕ => gN v ((k0 : ℝ) + k)) ∧
      ∑' k : ℕ, gN v ((k0 : ℝ) + k) ≤ gN v k0 / (1 - rexp (-(k0 : ℝ) / v)) := by
  set r := rexp (-(k0 : ℝ) / v) with hr
  have hk0' : (0 : ℝ) < k0 := by exact_mod_cast hk0
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hv)
  have hg : HasSum (fun k : ℕ => gN v k0 * r ^ k) (gN v k0 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ k : ℕ, gN v ((k0 : ℝ) + k) ≤ gN v k0 * r ^ k := fun k => gN_shift_le hv hk0'.le k
  have hs : Summable (fun k : ℕ => gN v ((k0 : ℝ) + k)) :=
    Summable.of_nonneg_of_le (fun k => gN_nonneg _ _) hle hg.summable
  refine ⟨hs, ?_⟩
  calc ∑' k : ℕ, gN v ((k0 : ℝ) + k) ≤ ∑' k : ℕ, gN v k0 * r ^ k := hs.tsum_le_tsum hle hg.summable
    _ = gN v k0 / (1 - r) := by rw [hg.tsum_eq, div_eq_mul_inv]

theorem geom_le_inv {t : ℝ} (ht : 0 < t) :
    rexp (-t) / (1 - rexp (-t)) ≤ 1 / t ∧ 1 / (1 - rexp (-t)) ≤ 1 + 1 / t := by
  have h1 : rexp (-t) * (1 + t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have e : rexp (-t) * rexp t = 1 := by rw [← Real.exp_add]; simp
    have hp := (Real.exp_pos (-t)).le
    nlinarith
  have hr1 : rexp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hd : 0 < 1 - rexp (-t) := by linarith
  constructor
  · rw [div_le_div_iff₀ hd ht]; nlinarith
  · rw [div_le_iff₀ hd]
    have : (1 + 1 / t) * (1 - rexp (-t)) = 1 + 1 / t - rexp (-t) * (1 + t) / t := by field_simp; ring
    rw [this]
    have : rexp (-t) * (1 + t) / t ≤ 1 / t := div_le_div_of_nonneg_right h1 ht.le
    linarith

theorem tail_sum {V : ℝ} (hV : 0 < V) {B : ℕ} (hB : 0 < B) :
    Summable (fun y : ℤ => if (B : ℤ) < |y| then gN V y else 0) ∧
      ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) ≤ 2 * gN V B * (V / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨hf, -⟩ := sum_gN_shift hV 0
  simp only [add_zero] at hf
  have hsum : Summable (fun y : ℤ => if (B : ℤ) < |y| then gN V y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  refine ⟨hsum, ?_⟩
  set M : ℕ := B + 1
  have key : ∀ y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) =
      (if (M : ℤ) ≤ y then gN V y else 0) + (if y ≤ -(M : ℤ) then gN V y else 0) := by
    intro y
    have hM : (M : ℤ) = B + 1 := by simp [M]
    by_cases h1 : (M : ℤ) ≤ y
    · have h2 : ¬ y ≤ -(M : ℤ) := by omega
      have h3 : (B : ℤ) < |y| := by rw [abs_of_nonneg (by omega)]; omega
      simp [h1, h2, h3]
    · by_cases h2 : y ≤ -(M : ℤ)
      · have h3 : (B : ℤ) < |y| := by rw [abs_of_neg (by omega)]; omega
        simp [h1, h2, h3]
      · have h3 : ¬ (B : ℤ) < |y| := by rw [not_lt, abs_le]; constructor <;> omega
        simp [h1, h2, h3]
  have s1 : Summable (fun y : ℤ => if (M : ℤ) ≤ y then gN V y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  have s2 : Summable (fun y : ℤ => if y ≤ -(M : ℤ) then gN V y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  rw [tsum_congr key, s1.tsum_add s2, Analysis.tsum_ge_eq, Analysis.tsum_le_eq]
  have hneg : ∀ n : ℕ, gN V (((-((M : ℤ) + n)) : ℤ) : ℝ) = gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ)) := by
    intro n; push_cast; rw [← gN_even]; congr 1; simp [M]; ring
  have hpos : ∀ n : ℕ, gN V ((((M : ℤ) + n) : ℤ) : ℝ) = gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ)) := by
    intro n; push_cast; congr 1; simp [M]; ring
  simp only [hneg, hpos]
  set r := rexp (-(B : ℝ) / V) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hV)
  have hg : HasSum (fun n : ℕ => gN V B * r * r ^ n) (gN V B * r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ n : ℕ, gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤ gN V B * r * r ^ n := by
    intro n
    have := gN_shift_le hV hB'.le (n + 1)
    rw [pow_succ] at this; linarith [this]
  have hs : Summable (fun n : ℕ => gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => gN_nonneg _ _) hle hg.summable
  have hT : ∑' n : ℕ, gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤ gN V B * (V / B) := by
    calc ∑' n : ℕ, gN V ((B : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤ ∑' n : ℕ, gN V B * r * r ^ n :=
          hs.tsum_le_tsum hle hg.summable
      _ = gN V B * (r / (1 - r)) := by rw [hg.tsum_eq]; ring
      _ ≤ gN V B * (V / B) := by
          apply mul_le_mul_of_nonneg_left _ (gN_nonneg _ _)
          have ht : 0 < (B : ℝ) / V := div_pos hB' hV
          have := (geom_le_inv ht).1
          rw [hr, show -(B : ℝ) / V = -((B : ℝ) / V) by ring]
          calc rexp (-((B : ℝ) / V)) / (1 - rexp (-((B : ℝ) / V))) ≤ 1 / ((B : ℝ) / V) := this
            _ = V / B := by field_simp
  linarith

theorem pow_le_exp_nat (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ rexp n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

theorem exp_nat_le_pow (n : ℕ) : rexp n ≤ (2.7182818286 : ℝ) ^ n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n

theorem sqrt_two_pi_ge : (2.5066 : ℝ) ≤ √(2 * π) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have := Real.pi_gt_d6; nlinarith

theorem tail_num {V c B : ℝ} (hV : 0 < V) (hc : 0 < c) (hB : 0 < B) (hcB : c * V ≤ B ^ 2) :
    2 * gN V B * (V / B) ≤ 2 * rexp (-(c / 2)) / (√(2 * π) * √c) := by
  unfold gN
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have hp : 0 < √(2 * π) := by positivity
  have h1 : rexp (-B ^ 2 / (2 * V)) ≤ rexp (-(c / 2)) := by
    apply Real.exp_le_exp.2
    have : c / 2 ≤ B ^ 2 / (2 * V) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have e : -B ^ 2 / (2 * V) = -(B ^ 2 / (2 * V)) := by ring
    linarith
  have h2 : √c * √V ≤ B := by
    rw [← Real.sqrt_mul hc.le]
    calc √(c * V) ≤ √(B ^ 2) := Real.sqrt_le_sqrt hcB
      _ = B := Real.sqrt_sq hB.le
  have h3 : V / B ≤ √V / √c := by
    have hV' : V = √V * √V := (Real.mul_self_sqrt hV.le).symm
    calc V / B ≤ V / (√c * √V) := div_le_div_of_nonneg_left hV.le (by positivity) h2
      _ = √V / √c := by
        rw [div_eq_div_iff (by positivity) hsc.ne']; nth_rewrite 1 [hV']; ring
  have h4 : √(2 * π * V) = √(2 * π) * √V := Real.sqrt_mul (by positivity) V
  rw [h4]
  calc 2 * (rexp (-B ^ 2 / (2 * V)) / (√(2 * π) * √V)) * (V / B)
      ≤ 2 * (rexp (-(c / 2)) / (√(2 * π) * √V)) * (√V / √c) := by
        gcongr
    _ = 2 * rexp (-(c / 2)) / (√(2 * π) * √c) := by field_simp

theorem zN_i {V : ℝ} (hV : 496 ≤ V) {B : ℕ} (hB : 144 * V ≤ (B : ℝ) ^ 2) :
    Summable (fun y : ℤ => if (B : ℤ) < |y| then gN V y else 0) ∧
      ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) ≤ 1 / 2 ^ 107 := by
  have hV0 : 0 < V := by linarith
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB; linarith
    · exact h
  obtain ⟨hs, ht⟩ := tail_sum hV0 hB0
  refine ⟨hs, ht.trans ?_⟩
  refine (tail_num hV0 (by norm_num : (0 : ℝ) < 144) (by exact_mod_cast hB0) hB).trans ?_
  rw [show √(144 : ℝ) = 12 by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show -((144 : ℝ) / 2) = -((72 : ℕ) : ℝ) by norm_num, Real.exp_neg]
  have he := pow_le_exp_nat 72
  have hp := sqrt_two_pi_ge
  have hden : (2.7182818283 : ℝ) ^ 72 * 2.5066 * 12 ≤ rexp ((72 : ℕ) : ℝ) * √(2 * π) * 12 := by gcongr
  calc 2 * (rexp ((72 : ℕ) : ℝ))⁻¹ / (√(2 * π) * 12) = 2 / (rexp ((72 : ℕ) : ℝ) * √(2 * π) * 12) := by
        field_simp
    _ ≤ 2 / ((2.7182818283 : ℝ) ^ 72 * 2.5066 * 12) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ ≤ 1 / 2 ^ 107 := by norm_num

theorem zN_ii {V : ℝ} (hV : 496 ≤ V) {B : ℕ} (hB : (66564 / 496) * V ≤ (B : ℝ) ^ 2) :
    Summable (fun y : ℤ => if (B : ℤ) < |y| then gN V y else 0) ∧
      ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) ≤ 10.2 / 2 ^ 104 := by
  have hV0 : 0 < V := by linarith
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB; linarith
    · exact h
  obtain ⟨hs, ht⟩ := tail_sum hV0 hB0
  refine ⟨hs, ht.trans ?_⟩
  refine (tail_num hV0 (by norm_num : (0 : ℝ) < 66564 / 496) (by exact_mod_cast hB0) hB).trans ?_
  have hc : (258 / 22.2712 : ℝ) ≤ √(66564 / 496 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have he : (2.7182818283 : ℝ) ^ 67 * (1 + 50 / 496 + (50 / 496) ^ 2 / 2) ≤ rexp ((66564 / 496 : ℝ) / 2) := by
    rw [show (66564 / 496 : ℝ) / 2 = ((67 : ℕ) : ℝ) + 50 / 496 by norm_num, Real.exp_add]
    have h1 := pow_le_exp_nat 67
    have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 50 / 496)
    gcongr
  have hp := sqrt_two_pi_ge
  have hden : (2.7182818283 : ℝ) ^ 67 * (1 + 50 / 496 + (50 / 496) ^ 2 / 2) * 2.5066 * (258 / 22.2712) ≤
      rexp ((66564 / 496 : ℝ) / 2) * √(2 * π) * √(66564 / 496 : ℝ) := by gcongr
  rw [Real.exp_neg]
  calc 2 * (rexp ((66564 / 496 : ℝ) / 2))⁻¹ / (√(2 * π) * √(66564 / 496 : ℝ))
      = 2 / (rexp ((66564 / 496 : ℝ) / 2) * √(2 * π) * √(66564 / 496 : ℝ)) := by field_simp
    _ ≤ 2 / ((2.7182818283 : ℝ) ^ 67 * (1 + 50 / 496 + (50 / 496) ^ 2 / 2) * 2.5066 * (258 / 22.2712)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ ≤ 10.2 / 2 ^ 104 := by norm_num

theorem zeta_i {v : ℝ} (hv : 100 ≤ v) {k0 : ℕ} (hk : 144 * v < (k0 : ℝ) ^ 2) :
    Summable (fun k : ℕ => gN v ((k0 : ℝ) + k)) ∧ ∑' k : ℕ, gN v ((k0 : ℝ) + k) ≤ 0.71 / 2 ^ 107 := by
  have hv0 : 0 < v := by linarith
  have hk0 : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · subst h; simp at hk; linarith
    · exact h
  have hk0' : (0 : ℝ) < k0 := by exact_mod_cast hk0
  obtain ⟨hs, ht⟩ := zeta_tail hv0 hk0
  refine ⟨hs, ht.trans ?_⟩
  have hsv : 10 ≤ √v := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by linarith)
  have hsv0 : 0 < √v := by linarith
  have h12 : 12 * √v ≤ k0 := by
    have : √(144 * v) ≤ √((k0 : ℝ) ^ 2) := Real.sqrt_le_sqrt hk.le
    rwa [Real.sqrt_mul (by norm_num), show √(144 : ℝ) = 12 by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_sq hk0'.le] at this
  have hg : gN v k0 ≤ rexp (-72) / (√(2 * π) * √v) := by
    unfold gN
    rw [show √(2 * π * v) = √(2 * π) * √v from Real.sqrt_mul (by positivity) v]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.2
    have : 72 ≤ (k0 : ℝ) ^ 2 / (2 * v) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : -(k0 : ℝ) ^ 2 / (2 * v) = -((k0 : ℝ) ^ 2 / (2 * v)) := by ring
    linarith
  have hgeo := (geom_le_inv (div_pos hk0' hv0)).2
  rw [show -(k0 : ℝ) / v = -((k0 : ℝ) / v) by ring]
  have h1 : 1 / ((k0 : ℝ) / v) ≤ √v / 12 := by
    rw [one_div_div, div_le_div_iff₀ hk0' (by norm_num)]
    have : v = √v * √v := (Real.mul_self_sqrt hv0.le).symm
    nlinarith
  have hr1 : rexp (-((k0 : ℝ) / v)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := div_pos hk0' hv0; linarith)
  have hd : 0 < 1 - rexp (-((k0 : ℝ) / v)) := by linarith
  have hp := sqrt_two_pi_ge
  have he := pow_le_exp_nat 72
  calc gN v k0 / (1 - rexp (-((k0 : ℝ) / v))) = gN v k0 * (1 / (1 - rexp (-((k0 : ℝ) / v)))) := by ring
    _ ≤ rexp (-72) / (√(2 * π) * √v) * (1 + √v / 12) :=
        mul_le_mul hg (by linarith) (one_div_pos.2 hd).le (by positivity)
    _ = rexp (-72) / √(2 * π) * (1 / √v + 1 / 12) := by field_simp
    _ ≤ rexp (-72) / √(2 * π) * (1 / 10 + 1 / 12) := by
        gcongr
    _ ≤ 1 / ((2.7182818283 : ℝ) ^ 72 * 2.5066) * (1 / 10 + 1 / 12) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have e : rexp (-72) / √(2 * π) = 1 / (rexp ((72 : ℕ) : ℝ) * √(2 * π)) := by
          rw [Real.exp_neg]; push_cast; field_simp
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul he hp (by norm_num) (Real.exp_pos _).le
    _ ≤ 0.71 / 2 ^ 107 := by norm_num

theorem gN_mono {v v' k : ℝ} (hv : 0 < v) (hvv : v ≤ v') (hk : v' ≤ k ^ 2) : gN v k ≤ gN v' k := by
  unfold gN
  have hv' : 0 < v' := by linarith
  have ha : 0 < √(2 * π * v) := by positivity
  have hb : 0 < √(2 * π * v') := by positivity
  rw [div_le_div_iff₀ ha hb]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  set d := k ^ 2 / v - k ^ 2 / v'
  have hd1 : (v' - v) / v ≤ d := by
    have e : d - (v' - v) / v = (v' - v) * (k ^ 2 - v') / (v * v') := by simp only [d]; field_simp
    have : 0 ≤ (v' - v) * (k ^ 2 - v') / (v * v') := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have h2 : v' ≤ v * rexp d := by
    have h3 := Real.add_one_le_exp ((v' - v) / v)
    have h4 : rexp ((v' - v) / v) ≤ rexp d := Real.exp_le_exp.2 hd1
    have e : v * ((v' - v) / v + 1) = v' := by field_simp; ring
    nlinarith
  have e1 : ((2 : ℕ) : ℝ) * (-k ^ 2 / (2 * v)) = -(k ^ 2 / v') - d := by simp only [d]; push_cast; field_simp; ring
  have e2 : ((2 : ℕ) : ℝ) * (-k ^ 2 / (2 * v')) = -(k ^ 2 / v') := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; field_simp
  rw [e1, e2, Real.exp_sub]
  have hE : 0 < rexp (-(k ^ 2 / v')) := Real.exp_pos _
  have hD : 0 < rexp d := Real.exp_pos _
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have : rexp (-(k ^ 2 / v')) * (2 * π * v') ≤ rexp (-(k ^ 2 / v')) * (2 * π * (v * rexp d)) := by
    gcongr
  nlinarith [Real.pi_pos]

theorem zeta_ii {v : ℝ} (hv : 100 ≤ v) (hv' : v ≤ 496) {k0 : ℕ} (hk0 : k0 = 256) :
    Summable (fun k : ℕ => gN v ((k0 : ℝ) + k)) ∧ ∑' k : ℕ, gN v ((k0 : ℝ) + k) ≤ 18.5 / 2 ^ 104 := by
  subst hk0
  have hv0 : 0 < v := by linarith
  obtain ⟨hs, ht⟩ := zeta_tail hv0 (k0 := 256) (by norm_num)
  refine ⟨hs, ht.trans ?_⟩
  push_cast
  have hm : gN v 256 ≤ gN 496 256 := gN_mono hv0 hv' (by norm_num)
  have hr : rexp (-(256 : ℝ) / v) ≤ rexp (-(16 / 31)) := by
    apply Real.exp_le_exp.2
    have : (16 / 31 : ℝ) ≤ 256 / v := by rw [le_div_iff₀ hv0]; linarith
    have e : -(256 : ℝ) / v = -(256 / v) := by ring
    linarith
  have hS6 : (∑ i ∈ Finset.range 6, (16 / 31 : ℝ) ^ i / (i.factorial : ℝ)) ≤ rexp (16 / 31) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  have hS6' : (1.6755 : ℝ) ≤ ∑ i ∈ Finset.range 6, (16 / 31 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hr2 : rexp (-(16 / 31 : ℝ)) ≤ 1 / 1.6755 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd : 1 - 1 / 1.6755 ≤ 1 - rexp (-(256 : ℝ) / v) := by linarith
  have hE : (2.7182818283 : ℝ) ^ 66 * (1 + 2 / 31 + (2 / 31) ^ 2 / 2) ≤ rexp ((256 : ℝ) ^ 2 / (2 * 496)) := by
    rw [show (256 : ℝ) ^ 2 / (2 * 496) = ((66 : ℕ) : ℝ) + 2 / 31 by norm_num, Real.exp_add]
    have h1 := pow_le_exp_nat 66
    have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 31)
    gcongr
  have hsq : (55.82 : ℝ) ≤ √(2 * π * 496) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; have := Real.pi_gt_d6; nlinarith
  have hg : gN 496 256 ≤ 1 / ((2.7182818283 : ℝ) ^ 66 * (1 + 2 / 31 + (2 / 31) ^ 2 / 2) * 55.82) := by
    have e : gN 496 256 = 1 / (rexp ((256 : ℝ) ^ 2 / (2 * 496)) * √(2 * π * 496)) := by
      unfold gN
      rw [show -(256 : ℝ) ^ 2 / (2 * 496) = -((256 : ℝ) ^ 2 / (2 * 496)) by ring, Real.exp_neg]
      field_simp
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hE hsq (by norm_num) (Real.exp_pos _).le)
  have hpos : 0 < 1 - 1 / (1.6755 : ℝ) := by norm_num
  calc gN v 256 / (1 - rexp (-(256 : ℝ) / v)) ≤ gN 496 256 / (1 - 1 / 1.6755) :=
        div_le_div₀ (gN_nonneg _ _) hm hpos hd
    _ ≤ 1 / ((2.7182818283 : ℝ) ^ 66 * (1 + 2 / 31 + (2 / 31) ^ 2 / 2) * 55.82) / (1 - 1 / 1.6755) := by
        gcongr
    _ ≤ 18.5 / 2 ^ 104 := by norm_num

theorem gN_min {V0 v k : ℝ} (h1 : 124 ≤ V0) (h2 : V0 ≤ 496) (h3 : V0 - 1 ≤ v) (h4 : v ≤ V0)
    (hk : k ^ 2 ≤ 100 * V0) : 1.38 / 2 ^ 79 ≤ gN v k := by
  have hv0 : 0 < v := by linarith
  have hx : k ^ 2 / (2 * v) ≤ 50 + 50 / 123 := by
    rw [div_le_iff₀ (by positivity)]
    have : 50 / 123 * (2 * v) ≥ 100 := by nlinarith
    nlinarith
  have hexp : rexp (50 / 123 : ℝ) ≤ (∑ m ∈ Finset.range 6, (50 / 123 : ℝ) ^ m / (m.factorial : ℝ)) +
      (50 / 123 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  have hU : (∑ m ∈ Finset.range 6, (50 / 123 : ℝ) ^ m / (m.factorial : ℝ)) +
      (50 / 123 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) ≤ 1.50157 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have h50 : rexp ((50 : ℕ) : ℝ) ≤ (2.7182818286 : ℝ) ^ 50 := exp_nat_le_pow 50
  have hE : rexp (50 + 50 / 123 : ℝ) ≤ (2.7182818286 : ℝ) ^ 50 * 1.50157 := by
    rw [Real.exp_add, show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num]
    exact mul_le_mul h50 (hexp.trans hU) (Real.exp_pos _).le (by positivity)
  have hsq : √(2 * π * v) ≤ 55.826 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d6
    have : 2 * π * v ≤ 2 * π * 496 := by have := Real.pi_pos; nlinarith
    nlinarith
  unfold gN
  have hnum : rexp (-(50 + 50 / 123 : ℝ)) ≤ rexp (-k ^ 2 / (2 * v)) := by
    apply Real.exp_le_exp.2
    have e : -k ^ 2 / (2 * v) = -(k ^ 2 / (2 * v)) := by ring
    linarith
  have hsp : 0 < √(2 * π * v) := by positivity
  calc (1.38 : ℝ) / 2 ^ 79 ≤ 1 / ((2.7182818286 : ℝ) ^ 50 * 1.50157 * 55.826) := by norm_num
    _ ≤ 1 / (rexp (50 + 50 / 123 : ℝ) * √(2 * π * v)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul hE hsq hsp.le (by positivity)
    _ = rexp (-(50 + 50 / 123 : ℝ)) / √(2 * π * v) := by rw [Real.exp_neg]; field_simp
    _ ≤ rexp (-k ^ 2 / (2 * v)) / √(2 * π * v) := div_le_div_of_nonneg_right hnum hsp.le

end Rime.Lemmas.Sampler.S.Asm
