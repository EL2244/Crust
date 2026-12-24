import RobustTables.Statement.Verified
import RobustTables.Witness.RateNumbers
import MoulinTables.Proof.Honest.Noise
import MoulinCores.Proof.Sampled.Rows

/-! # The premises of the claim on signatures but for hints

The chains that the rule picks lie under the caps on the rows, the sampler and the exact draw are capped, and the written rule audits as the claim asks. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm Rows
open MoulinCores (bits width)
open MoulinCores.ChainRows (width_eq squares_last squares)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

namespace Rows
/-- A picked chain passes the least width by one step at most. -/
theorem picked_le {W : ℝ} {c : ℕ × ℕ} (h : MoulinCores.Picked W c) : 0 ≤ width c ∧ width c ≤ W + 13.2 := by
  obtain ⟨m, a⟩ := c
  obtain ⟨lo, -, at', least⟩ := h
  refine ⟨by rw [width_eq]; exact Real.sqrt_nonneg _, ?_⟩
  cases a with
  | zero => exact absurd at' (not_le.2 lo)
  | succ a =>
    have below : width (m, a) < W := not_le.1 fun e => by have := least e; dsimp only at this; omega
    have s : (0 : ℝ) ≤ squares m 0 := Nat.cast_nonneg _
    have u0 : 0 ≤ width (m, a) := by rw [width_eq]; exact Real.sqrt_nonneg _
    have u2 : width (m, a) ^ 2 = 13.2 ^ 2 * (squares m 0 + a ^ 2) := by
      rw [width_eq, Real.sq_sqrt (by positivity), squares_last]; push_cast; ring
    have u1 : 13.2 * a ≤ width (m, a) := (abs_le_of_sq_le_sq' (by rw [u2]; nlinarith) u0).2
    refine le_trans ?_ (add_le_add_left below.le _)
    rw [width_eq, squares_last]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    nlinarith
/-- The summed variance of a panel of `T ≤ k h` members at the picked width. -/
theorem panel_le {V k : ℝ} {n h T : ℕ} {c : ℕ × ℕ} (n16 : 16 ≤ n) (h1 : 1 ≤ h) (T17 : T ≤ 17) (V0 : 0 ≤ V) (V1 : V ≤ 60000 ^ 2) (hk : (T : ℝ) ≤ k * h)
    (pk : MoulinCores.Picked (2 ^ n * √(V / h)) c) : T * (width c / 2 ^ n) ^ 2 ≤ k * V + 1000 := by
  obtain ⟨w0, w1⟩ := picked_le pk
  have h0 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have t1 : (T : ℝ) ≤ 17 := by exact_mod_cast T17
  have g : (2 : ℝ) ^ 16 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two n16
  have r0 := Real.sqrt_nonneg (V / h)
  have r2 := Real.sq_sqrt (show 0 ≤ V / h by positivity)
  have r1 : √(V / h) ≤ 60000 := Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_self V0 h0).trans V1⟩
  have a : width c / 2 ^ n ≤ √(V / h) + 0.0003 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b : (width c / 2 ^ n) ^ 2 ≤ V / h + 37 := (pow_le_pow_left₀ (by positivity) a 2).trans (by nlinarith)
  have e : T * (V / h) ≤ k * V := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b t0]
end Rows

theorem Rows.smooth_first : Row.three.smooth₁ = 2.6 * (516 * 8380417 / 2 ^ 17) ^ 2 := by simp only [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]; norm_num
theorem Rows.wideLoss_mem (p : Profile) : 0.026 ≤ wideLoss p ∧ wideLoss p ≤ 0.071 := by unfold wideLoss; split_ifs <;> norm_num
/-- **The picked chains lie under the caps,** for panels with `2 T₁ ≤ 7 (T₁ - f)` and `T₂ ≤ 2 (T₂ - f)`, at most 17 members and 11 or more digits. The price of wide noise is at most
0.049 if `3 T₁ ≤ 10 (T₁ - f)`, and 0.026 if `T₁ ≤ 3 (T₁ - f)`. -/
theorem caps_met (h : Met p d X) (h₁ : 2 * p.T₁ ≤ 7 * (p.T₁ - p.f)) (h₂ : p.T₂ ≤ 2 * (p.T₂ - p.f)) (t₁ : p.T₁ ≤ 17) (t₂ : p.T₂ ≤ 17) (r : 11 ≤ X.digits) :
    (p.T₁ * p.dev.1 ^ 2 ≤ 100400 ^ 2 ∧ p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2 ∧ digitError X.digits p.T₂ ≤ 36000) ∧
      (3 * p.T₁ ≤ 10 * (p.T₁ - p.f) → wideLoss p ≤ 0.049) ∧ (p.T₁ ≤ 3 * (p.T₁ - p.f) → wideLoss p ≤ 0.026) := by
  obtain ⟨-, -, a₁, a₂⟩ := h.ok.profile.sizes
  have v₁ := smooth_first
  have v₂ : Row.three.smooth₂ = 1.7 * (43 * 8380417 / 2 ^ 16) ^ 2 := by simp only [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]; norm_num
  have x {k w : ℝ} (hk : (p.T₁ : ℝ) ≤ k * (p.T₁ - p.f : ℕ)) (hw : k * (Row.three.smooth₁ + 32 * 1183 ^ 2) + 1000 ≤ w ^ 2) : p.T₁ * p.dev.1 ^ 2 ≤ w ^ 2 := by
    rw [h.dev]
    exact (panel_le (n := 17) (by norm_num) (by omega) t₁ (by rw [v₁]; norm_num) (by rw [v₁]; norm_num) hk h.picked.1).trans hw
  have y := panel_le (k := 2) (n := 16) le_rfl (by omega) t₂ (by rw [v₂]; norm_num) (by rw [v₂]; norm_num) (by exact_mod_cast h₂) h.picked.2
  refine ⟨⟨x (k := 7 / 2) ?_ (by rw [v₁]; norm_num), ?_, ?_⟩, fun e => ?_, fun e => ?_⟩
  · have : (2 * p.T₁ : ℝ) ≤ 7 * (p.T₁ - p.f : ℕ) := by exact_mod_cast h₁
    linarith
  · rw [h.dev]; exact y.trans (by rw [v₂]; norm_num)
  · have : q * p.T₂ / 2 ^ (X.digits + 1) ≤ q * 17 / 2 ^ 12 :=
      (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ X.digits + 1)) (by positivity)).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ t₂))
    have e : q * 17 / 2 ^ 12 = 34782 := by decide
    rw [digitError]; omega
  · have : (3 * p.T₁ : ℝ) ≤ 10 * (p.T₁ - p.f : ℕ) := by exact_mod_cast e
    have := x (k := 10 / 3) (w := 98000) (by linarith) (by rw [v₁]; norm_num)
    unfold wideLoss; split_ifs <;> norm_num
  · exact (if_pos (x (k := 3) (by exact_mod_cast e) (by rw [v₁]; norm_num))).le
/-- **Small panels pay more or meet no cap,** at all widths. The price of wide noise is 0.071 for 7 members beside 5 and at least 0.049 for 10 beside 7, and no sampler is capped if
`T₁ ≥ 3.51 (T₁ - f)`. -/
theorem small_panels (ok : p.Ok) : (p.f = 5 ∧ p.T₁ = 7 → wideLoss p = 0.071) ∧ (p.f = 7 ∧ p.T₁ = 10 → 0.049 ≤ wideLoss p) ∧
    (351 * (p.T₁ - p.f) ≤ 100 * p.T₁ → ∀ (X : Firm p) ν F, ¬ X.Capped ν F) := by
  have w := ok.widths.2.2.1
  rw [smooth_first] at w
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun e X ν F c => ?_⟩
  · rw [a, b] at w
    rw [wideLoss, b, if_neg (by norm_num at w ⊢; linarith), if_neg (by norm_num at w ⊢; linarith)]
  · rw [a, b] at w
    rw [wideLoss, b, if_neg (by norm_num at w ⊢; linarith)]
    split_ifs <;> norm_num
  · have e' : (351 * (p.T₁ - p.f : ℕ) : ℝ) ≤ 100 * p.T₁ := by exact_mod_cast e
    have a := mul_le_mul_of_nonneg_right e' (sq_nonneg p.dev.1)
    have b := c.1.1
    norm_num at w b
    linarith
/-- **The sampler on chains and the exact draw are capped,** if the profile meets the caps. -/
theorem narrow_met (h : Met p d X) (pr : p.T₁ * p.dev.1 ^ 2 ≤ 100400 ^ 2 ∧ p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2 ∧ digitError X.digits p.T₂ ≤ 36000) :
    X.Capped (drawn 17 d) (Real.exp (bits 88.4)) ∧ X.Capped (exactNoise 17 p.dev · 0) 1 := by
  have dev := MoulinTables.Rate.dev_ge h.ok.profile
  refine ⟨⟨pr, roundings 17, ?_, fun δ hδ => ?_⟩, pr, pure 0, fun a => .of_eq (PMF.pure_bind ..).symm (by simp), fun δ hδ => ?_⟩
  · rw [h.dev] at dev ⊢
    exact chainNoise .three d h.fit dev.1 dev.2
  · obtain ⟨u, hu, hδ⟩ := (PMF.mem_support_bind_iff ..).1 hδ
    obtain ⟨v, hv, hδ⟩ := (PMF.mem_support_bind_iff ..).1 hδ
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hδ
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨a, b⟩ := boxInt_range hu i
      have a' : (-65536 : ℝ) ≤ u i := by exact_mod_cast a
      have b' : (u i : ℝ) ≤ 65535 := by exact_mod_cast b
      rw [abs_le]; constructor <;> norm_num <;> linarith
    · obtain ⟨a, b⟩ := boxInt_range hv i
      have a' : (-32768 : ℝ) ≤ v i := by exact_mod_cast a
      have b' : (v i : ℝ) ≤ 32767 := by exact_mod_cast b
      rw [abs_le]; constructor <;> norm_num <;> linarith
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hδ
    simp
/-- The factor of the chains is under 1.001 among 25 holders. -/
theorem Rows.factor_le {N : ℕ} (hN : N ≤ 25) : Real.exp (bits 88.4) ^ N ≤ 1.001 := by
  have b := Honest.bits_le (x := 88.4) (n := 20) (by norm_num)
  have n : (N : ℝ) ≤ 25 := by exact_mod_cast hN
  have z := Honest.bits_pos 88.4
  rw [← Real.exp_nat_mul]
  refine (Real.exp_le_exp.2 (show _ ≤ 0.0001 by norm_num at b ⊢; nlinarith)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
/-- **The written rule audits one of 36 attempts.** -/
theorem rule_audited (h : Laid X) (k : ℕ) (msg : Books p → Bytes) : X.Audited (rule X k msg) 35 36 := fun B b a e => (rule_batches h msg B b a e).2.2.2

end RobustTables.Witness
