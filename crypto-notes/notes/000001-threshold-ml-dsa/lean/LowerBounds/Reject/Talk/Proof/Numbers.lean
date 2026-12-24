import LowerBounds.Reject.Talk.Statement
import LowerBounds.Reject.Gauss.Proof.Local
/-! # The counts at ML-DSA-65's numbers -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Real Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal

variable {T J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem Mldsa65.challengesOk {S : Setting T 11 256 J D Ω} (h : Mldsa65 S) : S.ChallengesOk 49 := fun d k => by
  obtain ⟨c, hc, e⟩ := h.2.2.1 d k
  rw [e]; exact negacyclic_ok hc

/-- The polynomial `1 + X + … + X^48` is a challenge. -/
theorem isChallenge_ones : IsChallenge fun k => if k.val < 49 then 1 else 0 :=
  ⟨fun k => by dsimp only; split_ifs <;> simp, by decide +kernel⟩

/-- Hard key parts are wide, with `b₀ = 0.020277`. The condition reads no challenge, so any fixed one serves. -/
theorem Mldsa65.wide {S : Setting T 11 256 J D Ω} (h : Mldsa65 S) : S.gauss.Wide 49 weight65 0.020277 :=
  wide65 (M := ⟨PMF.pure (), fun _ => negacyclic fun k => if k.val < 49 then 1 else 0, S.width, S.share, S.spread,
      fun _ _ => 0⟩)
    ⟨fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, h.1, h.2.1, fun _ => ⟨_, isChallenge_ones, rfl⟩, h.2.2.2⟩

/-- At the cut 8 and the error `2^-64`, a value of `κ` that the bound allows for `a` in the place of `T`. -/
theorem kappa_le {a s κ : ℝ} (ha : 0 ≤ a) (hs : s ^ 2 ≤ 0.96465 * a) (hκ : κ ≤ level 8 * s * 0.020277) :
    κ ≤ level 8 * √(discount (256 : ℕ) 49 weight65 * a) * 0.020277 := by
  have hL := level_pos (K := 8) (by norm_num)
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * a) := le_sqrt_of_sq_le (hs.trans (by gcongr; exact discount65))
  exact hκ.trans (by gcongr)

/-- The bound with `a` factors and the errors of `b` parties, as a count of attempts. -/
theorem bound_le_count {a : ℕ} {b κ N : ℝ} (hb0 : 0 ≤ b) (hκ0 : 0 ≤ κ) (hN : 0 < N) (hb : b * (0.009338 : ℝ) < 1)
    (hc : N ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ a * (1 - b * 0.009338)) :
    (exp (-κ) / (1 - gain (1 / 2 ^ 64) 8)) ^ a / (1 - b * gain (1 / 2 ^ 64) 8) ≤ 1 / N := by
  have hx := gain_eight
  have h1 : 0 < 1 - gain (1 / 2 ^ 64) 8 := by linarith
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow, div_div]
  refine one_div_le_one_div_of_le hN (hc.trans ?_)
  have h2 : 0 ≤ 1 - b * (0.009338 : ℝ) := by linarith
  gcongr
  exact Real.sum_le_exp_of_nonneg hκ0 9

theorem ofReal_one_div {N : ℕ} (hN : 0 < N) : ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

theorem plain65_le (H : LowerBound) [Countable Msg] {P : Plain T 11 256 1 D Ω Msg} (hP : P.Ok)
    (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) {s κ : ℝ} {N : ℕ} (hs : s ^ 2 ≤ 0.96465 * T) (hκ0 : 0 ≤ κ)
    (hκ2 : κ ≤ 2) (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N) (hT : T * (0.009338 : ℝ) < 1)
    (hc : N ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ T * (1 - T * 0.009338)) :
    P.pass ≤ 1 / (N : ℝ≥0∞) := by
  have hT' : T * gain (1 / 2 ^ 64) 8 ≤ T * 0.009338 := mul_le_mul_of_nonneg_left gain_eight (Nat.cast_nonneg T)
  refine (H T 11 256 D Ω Msg P 49 (1 / 2 ^ 64) 0.020277 8 κ weight65 hP h.1 (by norm_num) h.challengesOk weights65
    h.wide (by norm_num) hk (by norm_num) (hT'.trans_lt hT) hκ0 hκ2 (kappa_le (Nat.cast_nonneg T) hs hκ)).trans ?_
  rw [← ofReal_one_div hN]
  exact ENNReal.ofReal_le_ofReal (bound_le_count (Nat.cast_nonneg T) hκ0 (by exact_mod_cast hN) hT hc)

theorem attempts_of (H : LowerBound) : AttemptsMldsa65 := by
  refine fun D Ω Msg _ _ _ => ⟨fun P hP h hk => ?_, fun P hP h hk => ?_, fun P hP h hk => ?_⟩
  · refine plain65_le H hP h hk (s := 2.94649) (κ := 0.4852) (N := 66) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine plain65_le H hP h hk (s := 3.5412) (κ := 0.5831) (N := 1500) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine plain65_le H hP h hk (s := 4.04957) (κ := 0.66685) (N := 60000) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Talk
