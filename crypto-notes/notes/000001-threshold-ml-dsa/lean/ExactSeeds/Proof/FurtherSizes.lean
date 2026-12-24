import ExactSeeds.Statement.Further
import ExactSeeds.Proof.GameSizes
import ExactSeeds.Proof.GameTheta
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Kept
import ExactSeeds.Witness.Delta
/-! # The sizes of the strong game's terms, of eight attempts at once and of the factor, and the share of regular matrices -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Common.Regularity Online Further
open scoped BigOperators

/-- At the design's slots `δ` lies between `0.5653 · 2^-70` and `0.6063 · 2^-70`. -/
theorem delta_between : 0.5653 / 2 ^ 70 ≤ design.delta ∧ design.delta ≤ 0.6063 / 2 ^ 70 := by
  have a := Witness.lt_low_rate design.low (c := 26) (t := 269144044) le_rfl (by decide +kernel)
  have b := Witness.lt_nonce_rate design.kept (c := 17) (t := 98386033) le_rfl (by decide +kernel)
  have c := Witness.lt_nonce_rate design.fresh (c := 15) (t := 239509314) le_rfl (by decide +kernel)
  exact ⟨le_trans (by norm_num) (add_lt_add (add_lt_add a b) c).le,
    (add_le_add (add_le_add low_rate_le kept_rate_le) fresh_rate_le).trans (by norm_num)⟩

theorem mean_fine_le : 𝔼 A, fine A ≤ 1 / 2 ^ 250 := Common.Regularity.Main.meanFine.2.trans
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))

/-- A middle term has at most `N` times the mean of one attempt's term over a uniform matrix. -/
theorem middle_le (N : ℕ) (term : Mat → ℝ) {x b : ℝ} (hN : (N : ℝ) ≤ x) (h0 : 0 ≤ b) (h : 𝔼 A, term A ≤ b) :
    middle N term ≤ x * b := by
  rw [middle, expect_comm, show (fun rho : Rho => 𝔼 e : Rho → Mat, min 1 ((N : ℝ) * term (e rho))) =
    fun _ => 𝔼 A, min 1 ((N : ℝ) * term A) from
      funext fun rho => LowerBounds.Exact.expect_coord rho fun A => min 1 ((N : ℝ) * term A), expect_const univ_nonempty]
  refine (expect_le_expect fun A _ => min_le_right _ _).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hN h0)

variable {f : ℕ} (hf : f ≤ 12) (carry : Bool)
include hf
theorem mean_term : 𝔼 A, (⟨design, f, carry⟩ : Setting).term A ≤
    1 / 2 ^ 250 + 3 / 2 ^ 220 + if carry then 2 / 2 ^ 198 else 0 := by
  have hw := meanWide ((f + 1) * 1023) (by omega)
  have hk : 𝔼 A, kept A ≤ 1 / 2 ^ 198 := meanKept
  have e (A) : (⟨design, f, carry⟩ : Setting).term A =
      1 / 2 * fine A + 3 * wide ((f + 1) * 1023) A + (if carry then 2 else 0) * kept A := by
    show _ + _ + (if carry = true then _ else _) = _
    split_ifs <;> simp only [Setting.B] <;> ring
  have := mean_fine_le
  have : (0 : ℝ) ≤ 1 / 2 ^ 250 := by positivity
  simp only [e, expect_add_distrib, ← mul_expect]
  split_ifs <;> linarith
theorem mean_strongTerm {L : ℕ} (hL : L + 1 ≤ 2 ^ 64) : 𝔼 A, strongTerm ⟨design, f, carry⟩ L A ≤
    3 / 2 ^ 250 + 4 / 2 ^ 220 + if carry then 2 / 2 ^ 198 else 0 := by
  have hw := meanWide ((f + 1) * 1023) (by omega)
  have hl : ((L : ℝ) + 1) / 2 ^ 3600 ≤ 1 / 2 ^ 250 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc ((L : ℝ) + 1) * 2 ^ 250 ≤ 2 ^ 64 * 2 ^ 250 := by gcongr; exact_mod_cast hL
      _ = 2 ^ 314 := by rw [← pow_add]
      _ ≤ 2 ^ 3600 := pow_le_pow_right₀ one_le_two (by norm_num)
  have := mean_term hf carry
  have := mean_fine_le
  have : (0 : ℝ) ≤ 1 / 2 ^ 250 := by positivity
  simp only [strongTerm, Setting.B, expect_add_distrib, ← expect_div, expect_const univ_nonempty]
  generalize ((L : ℝ) + 1) / 2 ^ 3600 = g at hl
  linarith
omit hf

/-- **The strong game's terms.** -/
theorem strongSizes : StrongSizes := fun f N L carry hf hN hL =>
  (middle_le N _ hN (by positivity) (mean_strongTerm hf carry hL)).trans (by cases carry <;> norm_num)

theorem exp_eight : Real.exp 0.116 ≤ 1.13 := by
  have := Real.exp_bound' (x := 0.116) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  refine this.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
/-- The factor of `N ≤ x` attempts at the design's slots. -/
theorem theta_design_le (f : ℕ) (carry : Bool) {N : ℕ} {x : ℝ} (hN : (N : ℝ) ≤ x) :
    (⟨design, f, carry⟩ : Setting).theta ^ N ≤ Real.exp (1.2501 * (x * (0.6063 / 2 ^ 70))) :=
  theta_pow_le _ N designDelta.1 (delta_between.2.trans (by norm_num))
    (mul_le_mul hN delta_between.2 designDelta.1 ((Nat.cast_nonneg N).trans hN))

/-- **Eight attempts at once.** -/
theorem eightAtOnce : EightAtOnce := fun f N L carry hf hN hL =>
  ⟨(theta_design_le f carry hN).trans (le_trans (Real.exp_le_exp.2 (by norm_num)) exp_eight),
    (middle_le N _ hN (by positivity) (mean_term hf carry)).trans (by cases carry <;> norm_num),
    (middle_le N _ hN (by positivity) (mean_strongTerm hf carry hL)).trans (by cases carry <;> norm_num)⟩

/-- At `2^70` attempts the factor is at least 2. -/
theorem two_le_theta (f : ℕ) (carry : Bool) : 2 ≤ (⟨design, f, carry⟩ : Setting).theta ^ 2 ^ 70 := by
  obtain ⟨lo, hi⟩ := delta_between
  have d0 := designDelta.1
  have d1 : design.delta ≤ 1 / 2 := hi.trans (by norm_num)
  have t : 1 + 5 / 4 * (0.5653 / 2 ^ 70) ≤ (⟨design, f, carry⟩ : Setting).theta := by
    refine le_trans (b := 1 + 5 / 4 * design.delta) (by linarith) ?_
    show _ ≤ (1 + design.delta / 4) / (1 - design.delta)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have b : (1.011 : ℝ) ≤ (1 + 5 / 4 * (0.5653 / 2 ^ 70)) ^ 2 ^ 64 :=
    le_trans (by norm_num) (one_add_mul_le_pow (by norm_num) (2 ^ 64))
  calc (2 : ℝ) ≤ 1.011 ^ 64 := by norm_num
    _ ≤ ((1 + 5 / 4 * (0.5653 / 2 ^ 70)) ^ 2 ^ 64) ^ 64 := pow_le_pow_left₀ (by norm_num) b 64
    _ = (1 + 5 / 4 * (0.5653 / 2 ^ 70)) ^ 2 ^ 70 := by rw [← pow_mul]; rfl
    _ ≤ _ := pow_le_pow_left₀ (by positivity) t _

/-- **The range of the factor.** -/
theorem factorRange : FactorRange := by
  intro f N carry S
  have one : 1 ≤ S.theta := Terms.one_le_theta S (delta_between.2.trans_lt (by norm_num))
  refine ⟨fun hN => (theta_design_le f carry hN).trans ?_,
    fun hN => (two_le_theta f carry).trans (pow_le_pow_right₀ one hN), fun hN => le_trans ?_ (pow_le_pow_right₀ one hN)⟩
  · exact (Real.exp_le_exp.2 (le_trans (by norm_num) Real.log_two_gt_d9.le)).trans_eq (Real.exp_log two_pos)
  · rw [show 2 ^ 77 = 2 ^ 70 * 128 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le_two (two_le_theta f carry) 128

/-- **Most matrices are regular,** by Markov's bound. -/
theorem usual : Usual := by
  intro f hf
  have hw := meanWide ((f + 1) * 1023) (by omega)
  have hk : 𝔼 A, kept A ≤ 1 / 2 ^ 198 := meanKept
  have := mean_fine_le
  refine (expect_le_expect (g := fun A => 2 ^ 80 * (fine A + wide ((f + 1) * 1023) A + 2 * kept A)) fun A _ => ?_).trans ?_
  · have := Terms.fine_nonneg A; have := Terms.wide_nonneg ((f + 1) * 1023) A; have := Terms.kept_nonneg A
    split_ifs with h
    · exact mul_nonneg (by positivity) (by linarith)
    · exact ((div_lt_iff₀' (by positivity)).1 (not_le.1 h)).le
  · simp only [expect_add_distrib, ← mul_expect]
    refine le_trans (b := 2 ^ 80 * (1 / 2 ^ 250 + 1 / 2 ^ 220 + 2 * (1 / 2 ^ 198))) (by gcongr) (by norm_num)

/-- **The term of one attempt** in the bound on many releases. -/
theorem jointSize : JointSize := by
  intro f carry A S h
  have := Terms.fine_nonneg A; have := Terms.kept_nonneg A
  have d : S.σ.delta ≤ 0.6063 / 2 ^ 70 := delta_between.2
  have e : (1 : ℝ) / 2 ^ 80 ≤ 0.001 / 2 ^ 70 := by norm_num
  rw [Further.Regular] at h
  split_ifs <;> linarith
end ExactSeeds.Proof
