import LargeTables.Proof.Signer.Verdict.Threshold

/-! # The chance of a pass, given the number -/
noncomputable section
namespace LargeTables.Signer.Ends
open Common Finset MoulinTables
open MoulinCores (Chal bits)
open MoulinCores.Threshold (bits_nat bits_pos bits_pow)
open scoped ENNReal

theorem tail_le : bits Row.three.tailBits ≤ 7.51e-14 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [bits_pow, show Row.three.tailBits * (5 : ℕ) = (218 : ℕ) by norm_num [Row.tailBits], bits_nat]
  norm_num
theorem le_test : 6.8e-13 ≤ bits 40.4 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (bits_pos _).le ?_
  rw [bits_pow, show (40.4 : ℝ) * (5 : ℕ) = (202 : ℕ) by norm_num, bits_nat]
  norm_num
/-- The gap ω between the index and the number. -/
def gap (D : Long) : ℝ := Row.three.circle * (index D / 128 - D.val / 2 ^ 64 + bits 43) - Row.three.level
theorem rate_eq (D : Long) : passRate D = Real.exp (-Row.three.level - gap D) := congrArg Real.exp (by rw [gap]; ring)
theorem gap_mem (D : Long) : 0 ≤ gap D ∧ gap D ≤ widest := by
  have L0 := Row.three.circle_pos
  have L1 := circle_le
  have m := margin_ge
  have g0 : (((D.val + lead : ℕ) : ℚ) / 2 ^ 57 : ℚ) ≤ index D := Int.le_ceil _
  have g1 : (index D : ℚ) < ((D.val + lead : ℕ) : ℚ) / 2 ^ 57 + 1 := Int.ceil_lt_add_one _
  have h0 : ((D.val : ℝ) + lead) / 2 ^ 57 ≤ index D := by have := (Rat.cast_le (K := ℝ)).2 g0; push_cast at this; exact this
  have h1 : (index D : ℝ) < ((D.val : ℝ) + lead) / 2 ^ 57 + 1 := by have := (Rat.cast_lt (K := ℝ)).2 g1; push_cast at this; exact this
  have e : gap D = margin + Row.three.circle * (index D / 128 - D.val / 2 ^ 64 - lead / 2 ^ 64) + Row.three.circle / 2 ^ 43 := by
    rw [gap, margin, bits43]; ring
  have a : 0 ≤ Row.three.circle * (index D / 128 - D.val / 2 ^ 64 - lead / 2 ^ 64) := mul_nonneg L0.le (by linarith)
  have b : Row.three.circle * (index D / 128 - D.val / 2 ^ 64 - lead / 2 ^ 64) ≤ Row.three.circle * (1 / 128) :=
    mul_le_mul_of_nonneg_left (by linarith) L0.le
  rw [e, widest]
  constructor <;> linarith

theorem chance (h : CoinTail) (s x : Pair) (c : Chal) (hν : ShortShift (shift c s)) (D : Long) :
    let r := Row.three; let rate := passRate D; let θ := logRatio r (shift c s) x; let ε := bits 40.4
    let b := (mean (unif (Fin (2 ^ 20))) fun U => r.coin.toOuterMeasure
      {E | (Kit.mk (D - statistic s x c + 2 ^ 22 * U.val + 2 ^ 42 * E.1) U E).Passes (index D)}).toReal
    (-r.farEnd widest ≤ θ) → b ≤ rate * Real.exp θ * (1 + ε) ∧ (θ ≤ r.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
      (r.level - bits 15 ≤ θ → θ ≤ r.topEnd → rate * Real.exp (r.level - bits 14) * (1 - ε) ≤ b) := by
  intro r rate θ ε b far
  obtain ⟨T, δ, eT, d0, d1, e⟩ := statistic_off s x hν
  have L0 : 0 < r.circle := r.circle_pos
  have L1 : r.circle ≤ 1.49 := circle_le
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = 2 ^ 57 * index D - D.val + T := ⟨_, rfl⟩
  obtain ⟨K, k0, k1, k2⟩ : ∃ K : ℕ, K ≤ 2 ^ 20 ∧ t % 2 ^ 42 ≤ 2 ^ 22 * K ∧ 2 ^ 22 * K < t % 2 ^ 42 + 2 ^ 22 :=
    ⟨((t % 2 ^ 42 + 2 ^ 22 - 1) / 2 ^ 22).toNat, by omega, by omega, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (t % 2 ^ 42 : ℤ) / 2 ^ 42 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ div_nonneg (Int.cast_nonneg (by omega)) (by positivity)
  have u1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]; exact_mod_cast (show t % 2 ^ 42 ≤ 2 ^ 42 by omega)
  have uK : u ≤ K / 2 ^ 20 ∧ K / 2 ^ 20 ≤ u + 1 / 2 ^ 20 := by
    have a : ((t % 2 ^ 42 : ℤ) : ℝ) ≤ 2 ^ 22 * K := by exact_mod_cast k1
    have b : (2 ^ 22 * K : ℝ) < (t % 2 ^ 42 : ℤ) + 2 ^ 22 := by exact_mod_cast k2
    rw [hu]; clear k1 k2 hu; generalize ((t % 2 ^ 42 : ℤ) : ℝ) = w at a b ⊢; constructor <;> linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = r.circle / 2 ^ 22 := ⟨_, rfl⟩
  have s0 : 0 < σ := hσ ▸ by positivity
  have s1 : σ ≤ 3.553e-7 := by rw [hσ]; linarith
  have dL : 0 ≤ r.circle * δ ∧ r.circle * δ ≤ 3.64e-13 := ⟨by positivity, by nlinarith⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = σ * (u + 1 / 2 ^ 21) - r.circle * δ := ⟨_, rfl⟩
  have X1 (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1) : |A - σ * y| ≤ 3.6e-7 := by
    rw [hA, abs_le]; constructor <;> nlinarith
  have hb : b = (mean (unif (Fin (2 ^ 20))) fun U => r.coin.toOuterMeasure {E | r.At (-((2 ^ 22 * U.val - t) / 2 ^ 42)) E}).toReal := by
    simp only [b, eT, passes_iff, ht]; rfl
  have two := mean_two k0 (fun y => Real.exp (A - σ * y)) fun _ => (Real.exp_pos _).le
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have K1 : (K : ℝ) ≤ 2 ^ 20 := by exact_mod_cast k0
  have t0 := bits_pos r.tailBits
  have t1 : bits r.tailBits ≤ 7.51e-14 := tail_le
  have t2 : 6.8e-13 ≤ ε := le_test
  have up (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1) : Real.exp (A - σ * y) ≤ 1 + (A - σ * y) + 1.3e-13 := by
    have a := X1 y y0 y1
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := A - σ * y) (a.trans (by norm_num))
    have h2 : (A - σ * y) ^ 2 ≤ 1.3e-13 := by rw [← sq_abs]; nlinarith [abs_nonneg (A - σ * y)]
    linarith [(abs_le.1 h1).2]
  have mid : -5.34e-13 ≤ A - σ * (K / 2 ^ 20) ∧ A - σ * (K / 2 ^ 20) ≤ 1.7e-13 := by
    rw [hA]; constructor <;> nlinarith [uK.1, uK.2]
  rw [hb, show rate = _ from rate_eq D]
  refine last_step h r (unif (Fin (2 ^ 20))) _ (fun U => A - σ * if U.val < K then 1 else 0) (lo := 1 - 5.34e-13) (hi := 1 + 3e-13)
    (fun U => ?_) (fun U => ?_) (gap_mem D).1 (gap_mem D).2 ?_ ?_ (by norm_num) (by nlinarith) (by nlinarith) (by linarith) far
  · have z : -((2 ^ 22 * (U.val : ℤ) - t) / 2 ^ 42) = (t - t % 2 ^ 42) / 2 ^ 42 + if U.val < K then 1 else 0 := by
      have := U.2
      split_ifs <;> omega
    have z' : (((t - t % 2 ^ 42) / 2 ^ 42 : ℤ) : ℝ) = (t - (t % 2 ^ 42 : ℤ)) / 2 ^ 42 := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast (show (t - t % 2 ^ 42) / 2 ^ 42 * 2 ^ 42 = t - t % 2 ^ 42 by omega)
    have tt : (t : ℝ) = 2 ^ 57 * index D - D.val + 2 ^ 64 * (δ - θ / r.circle) := by rw [ht, ← e]; push_cast; ring
    rw [z, Int.cast_add, z', hA, hσ, hu, gap, bits43, tt]
    change _ = r.level + (r.circle * _ - r.level) - _ - _
    split_ifs <;> push_cast <;> field_simp <;> ring
  · rw [show bits 15 = 1 / 2 ^ 15 by exact_mod_cast bits_nat 15]
    refine le_trans ?_ (show (3.6e-7 : ℝ) ≤ _ by norm_num)
    split_ifs <;> exact X1 _ (by norm_num) (by norm_num)
  · refine (ENNReal.ofReal_le_ofReal ?_).trans two.ge
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (A - σ * 1)) K0
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (A - σ * 0)) (sub_nonneg.2 K1)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [mid.1]
  · refine two.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have a := mul_le_mul_of_nonneg_left (up 1 zero_le_one le_rfl) K0
    have b := mul_le_mul_of_nonneg_left (up 0 le_rfl zero_le_one) (sub_nonneg.2 K1)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mid.2]

end LargeTables.Signer.Ends
