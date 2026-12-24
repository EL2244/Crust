import Mathlib
import CosetMassModel
/-! The step bounds at degree 64, with three lanes and multipliers of width 34, and with no hypothesis on cosets.
The radius r0 sets the scale: a step is small if it is at most 4 r0 at every place. -/
namespace Walk64
open MeasureTheory Real Finset IntegerGaussian GaussianCoinWalk RingWalk
open Walk (far)

theorem exp_neg_le (n : ℕ) (x : ℝ) (h : n ≤ x) : exp (-x) ≤ (1/2)^n := by
  have e : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  calc exp (-x) ≤ exp (n * (-1)) := exp_le_exp.2 (by linarith)
    _ = exp (-1) ^ n := exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le e n

theorem eps_le : eps (1 / 34^2 * (1 + 5)) ≤ (1/2)^50 := by
  have p := pi_gt_three
  have b : ∀ n : ℤ, (if n = 0 then 0 else exp (-π / (1 / 34^2 * (1 + 5)) * (n:ℝ)^2)) ≤ (1/2:ℝ)^60 * (1/2)^n.natAbs := fun n => by
    split_ifs with h
    · positivity
    rw [← pow_add]
    have n1 : (1:ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.2 h
    have e : (n:ℝ)^2 = (n.natAbs:ℝ)^2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [show -π / (1 / 34^2 * (1 + 5)) * (n:ℝ)^2 = -(π * (578 / 3) * (n:ℝ)^2) by ring, e]
    refine exp_neg_le _ _ ?_
    push_cast
    have : (n.natAbs:ℝ) ≤ (n.natAbs:ℝ)^2 := by nlinarith
    nlinarith
  have g := hasSum_geometric_two
  have s : HasSum (fun n : ℤ => (1/2:ℝ)^n.natAbs) (2 + 1/2 * 2) :=
    HasSum.of_nat_of_neg_add_one (by simpa using g) (by
      convert g.mul_left (1/2) using 2 with n
      rw [show (-((n:ℤ) + 1)).natAbs = n + 1 by omega, pow_succ'])
  refine (Summable.tsum_le_tsum b (sm' _ (by norm_num)) (s.summable.mul_left _)).trans ?_
  rw [tsum_mul_left, s.tsum_eq]; norm_num

/-- The multipliers' distribution exists. -/
theorem multipliers : ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ IsDG (1 / 34^2) μ :=
  exists_DG _ (by norm_num) (((eps_mono (by norm_num) (by norm_num)).trans eps_le).trans_lt (by norm_num))

variable {μ : Measure ℤ} [IsProbabilityMeasure μ] {q : ℕ} [NeZero q]

theorem gR_mono {u d : ℕ} [NeZero d] (κ : ℕ) (r C C' : ℝ) (h : C ≤ C') (y : Fin u → Fin d → ZMod q) : gR κ r C y ≤ gR κ r C' y :=
  min_le_min le_rfl (by gcongr)

/-- **W1.** After a small step, the mean potential exceeds the potential before it, at radius r + √3 B and constant 1.17 C, by at most 1/50000. -/
theorem small_step (hμ : IsDG (1 / 34^2) μ) (r r0 B C : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hB : 0 ≤ B) (hB' : B ≤ r0) (hC : 0 ≤ C)
    (hq : 2^21 * r0 < q) (y : Fin 3 → Fin (32+32) → ZMod q) (ξ : Fin 3 → Fin (32+32) → ℤ) (η : Fin 3 → Fin (32+32) → ZMod q)
    (hη : ∀ l, Pl (4 * r0) (dbl η l)) (hξ : ∀ j, Pl B (2 * ξ j)) :
    ∫ ρ, gR 2 r C (stepR y η ρ) ∂Fl μ 3 3 (32+32) ≤ gR 2 (r + √3 * B) (1.17 * C) (y + cst q ξ) + 1 / 50000 := by
  have p := pi_gt_three
  have r0p : 0 < r0 := by linarith
  have := ring_tail_bound (m := 32) (u := 3) (t := 3) hμ (by norm_num) 6 (by norm_num) 5 ((1/2)^50) ((1/2)^16) eps_le (by norm_num) (by norm_num)
    1 le_rfl (by norm_num) (by norm_num) _ rfl (by norm_num) r r0 (4 * r0) (32 * r0) B (800 * r0) (20000 * r0^2) C hr h0 (by positivity) hB hC
    (by linarith) (by linarith) (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [sq_nonneg r0])
    (by
      rw [far, show 2 * r0^2 / (r0^2 + (2 * (32 * r0) / 2)^2) = 2 / 1025 by field_simp; ring]; norm_num) y ξ η hη hξ
  have m := gR_mono (q := q) (1+1) (r + √((3:ℕ):ℝ) * B) _ (1.17 * C)
    (mul_le_mul_of_nonneg_right (show (1 + ((1 + (1/2:ℝ)^50) / 2)^3 / (1 - 2 * ((1 + (1/2:ℝ)^50) / 2)^3)) ≤ 1.17 by norm_num) hC) (y + cst q ξ)
  have t : exp (-((800 * r0)^2 / (20000 * r0^2))) ≤ (1/2)^32 :=
    exp_neg_le 32 _ (by rw [show (800 * r0)^2 / (20000 * r0^2) = 32 by field_simp; ring]; norm_num)
  have k : (1 + (1/2:ℝ)^50)^(2 * (3 * 32) * 3) ≤ 1 + (1/2)^30 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (add_one_le_exp ((1/2:ℝ)^50))) _).trans ?_
    rw [← exp_nat_mul]
    exact (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  have E0 : 0 ≤ ∫ ρ, gR (1+1) r C (stepR y η ρ) ∂Fl μ 3 3 (32+32) := integral_nonneg fun _ => (gI_mem _ _ _ hC _).1
  change _ ≤ gR (1+1) (r + √((3:ℕ):ℝ) * B) _ _ + _
  change ∫ ρ, gR (1+1) r C (stepR y η ρ) ∂Fl μ 3 3 (32+32) ≤ _
  generalize ∫ ρ, gR (1+1) r C (stepR y η ρ) ∂Fl μ 3 3 (32+32) = E at *
  generalize gR (1+1) (r + √((3:ℕ):ℝ) * B) (1.17 * C) (y + cst q ξ) = g at *
  generalize (1 + (1/2:ℝ)^50)^(2 * (3 * 32) * 3) = K at *
  have c : (4:ℝ) * (3:ℕ) * (32 + 32 : ℕ) = 768 := by norm_num
  rw [c] at this
  linarith

theorem cosets : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (θ : O), θ^(32 + 32) = -1 ∧ Function.Bijective (evd (d := 32 + 32) θ) ∧
    ∀ (q n : ℕ) [NeZero q] (μ : Measure ℤ) [IsProbabilityMeasure μ], IsDG (1 / 34^2) μ → Odd q → 8 ≤ n → n ≤ 64 → Cls μ (32 + 32) q n θ (1/64) := by
  obtain ⟨O, _, _, θ, h1, h2, h3⟩ := CosetMass.cls
  refine ⟨O, inferInstance, inferInstance, θ, h1, h2, fun q n _ μ _ hμ hq n8 n64 I hI c => ?_⟩
  have p := pi_gt_three
  have b : exp (-π * (1 - 1/2) * (64 * 1)) / √((1/2:ℝ)^64) ≤ 1/4 := by
    rw [show ((1/2:ℝ)^64) = ((1/2)^32)^2 by norm_num, sqrt_sq (by positivity), div_le_iff₀ (by positivity),
      show -π * (1 - 1/2) * (64 * 1) = -(32 * π) by ring]
    exact (exp_neg_le 96 _ (by push_cast; linarith)).trans (by norm_num)
  refine (h3 34 1 (1/2) _ 257 q n μ hμ (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by linarith) n64 hq I hI c).trans ?_
  have : 257 ≤ 2^(n+1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 9 ≤ n + 1 by omega))
  rw [min_eq_left this, min_self, div_le_iff₀ (by norm_num), div_le_iff₀ (by linarith)]
  push_cast; linarith

theorem spread (x : ℝ) (h : x = 5 * (π * (1 / 34^2)) * 64) : exp x * (((1 + (1/2:ℝ)^50)^2)^32 / (1 + (32:ℕ) * 5)) ≤ 1/64 := by
  have p := pi_lt_d2
  have e : exp x ≤ 2.42 := by
    have a : exp (7/8) * exp (1/8) = exp 1 := by rw [← exp_add]; norm_num
    have := exp_le_exp.2 (show x ≤ 7/8 by rw [h]; linarith)
    nlinarith [add_one_le_exp (1/8:ℝ), exp_one_lt_d9, exp_pos (7/8:ℝ)]
  exact (mul_le_mul_of_nonneg_right e (by positivity)).trans (by norm_num)

theorem long_multipliers : 2 * ((32 + 32 : ℕ):ℝ) * exp (-(π * (1 / 34^2) * 100^2)) ≤ (1/2)^18 := by
  have := exp_neg_le 25 (π * (1 / 34^2) * 100^2) (by push_cast; linarith [pi_gt_three])
  push_cast; linarith

/-- **W2.** After a step that is not small, the mean potential is at most 1/50000. The constant 2^17 is above 1.17^73. -/
theorem large_step (hμ : IsDG (1 / 34^2) μ) (odd : Odd q) (r r0 C : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hC : 0 ≤ C) (hC' : C ≤ 2^17)
    (hq : 2^21 * r0 < q) (y η : Fin 3 → Fin (32+32) → ZMod q) (hη : ¬ ∀ l, Pl (4 * r0) (dbl η l)) :
    ∫ ρ, gR 2 r C (stepR y η ρ) ∂Fl μ 3 3 (32+32) ≤ 1 / 50000 := by
  obtain ⟨O, _, _, θ, h1, h2, h3⟩ := cosets
  have r0p : 0 < r0 := by linarith
  refine (ring_class_bound (m := 32) hμ (by norm_num) 6 (by norm_num) 5 ((1/2)^50) eps_le (by norm_num) (by norm_num) θ h1 h2 33 (1/64) (4 * r0) (32 * r0) 100
    (by norm_num) (h3 q _ μ hμ odd (by norm_num) (by norm_num)) (by positivity) (by linarith) (spread _ (by field_simp; ring))
    (by push_cast; linarith) 2 r r0 C hr h0 (by positivity) hC y η hη).trans ?_
  have a : (1/64 + 2 * ((32 + 32 : ℕ):ℝ) * exp (-(π * (1 / 34^2) * 100^2)))^3 ≤ (1/64 + (1/2)^18)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [long_multipliers]) 3
  have b : max (far 2 r0 (2 * (32 * r0))) (C * (1/2)^(33 + 1)) ≤ (1/2)^17 := max_le
    (by rw [far, show 2 * r0^2 / (r0^2 + (2 * (32 * r0) / 2)^2) = 2 / 1025 by field_simp; ring]; norm_num) (by norm_num at hC' ⊢; linarith)
  exact (add_le_add a b).trans (by norm_num)

open Classical in
/-- **W3, one lane.** If a coefficient of [4Δ]_q exceeds Λ, then 2(y+γΔ) has a lift of size at most 4Λ at every place with probability at most 1/60. -/
theorem large_error {t : ℕ} (hμ : IsDG (1 / 34^2) μ) (odd : Odd q) (Λ : ℝ) (hΛ : 0 < Λ) (hq : 2^19 * Λ < q)
    (y : Fin (32+32) → ZMod q) (Δ : Fin t → Fin (32+32) → ZMod q) (hΔ : ∃ l i, Λ < |((4 * Δ l i).valMinAbs : ℝ)|) :
    ∫ γ, (if ∃ Y : Fin (32+32) → ℤ, (∀ i, (Y i : ZMod q) = 2 * (y + ∑ l, nmul (fun i => (γ l i : ZMod q)) (Δ l)) i) ∧ Pl (4 * Λ) Y
      then (1:ℝ) else 0) ∂Put μ t (32+32) ≤ 1 / 60 := by
  obtain ⟨O, _, _, θ, h1, h2, h3⟩ := cosets
  refine (ring_coeff_lift (m := 32) hμ (by norm_num) 6 (by norm_num) 5 ((1/2)^50) eps_le (by norm_num) (by norm_num) θ h1 h2 (1/64) Λ (4 * Λ) 100
    (by norm_num) (h3 q _ μ hμ odd (by norm_num) (by norm_num)) hΛ (by linarith) (spread _ (by field_simp; ring))
    (by push_cast; linarith) y Δ hΔ).trans ?_
  linarith [long_multipliers]
end Walk64
#print axioms Walk64.multipliers
#print axioms Walk64.small_step
#print axioms Walk64.large_step
#print axioms Walk64.large_error
