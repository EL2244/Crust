import Common.LowBits.Proof.FreshAttempt
/-! # Probes under a random oracle seldom all fail -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal
variable {W : World} {μ : PMF (Rho × Mat)} {T : Settles W μ} (Z : Lazy T)
attribute [local irreducible] sampleInBall result

theorem step_le {r z : ℝ≥0∞} (hr : r ≤ 1) (L : ℕ) : (r ^ L + L * z) * r + z ≤ r ^ (L + 1) + (L + 1 : ℕ) * z := by
  rw [add_mul, ← pow_succ, Nat.cast_succ, add_mul, one_mul, add_assoc]
  exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_right zero_le hr) le_rfl)
theorem passes_le {L : ℕ} (lo : 814 ≤ L) : (0.999 : ℝ) ^ L ≤ 0.44295 := by
  obtain ⟨j, rfl⟩ : ∃ j, L = 37 * 22 + j := ⟨L - 814, by omega⟩
  rw [pow_add, pow_mul]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
  exact (pow_le_pow_left₀ (by positivity) (show (0.999 : ℝ) ^ 37 ≤ 0.963659 by norm_num) 22).trans (by norm_num)

section Adds
include Z
theorem adds_attempt (A : Mat) (k : Pair) (mu : Bytes) : Adds T (Stock.attempt W.hash 55 A k mu) 2 := by
  rw [attempt_eq]
  exact (adds_sample _).bind fun _ => (Z.adds _).bind fun _ => (Z.adds _).bind fun _ => adds_pure _
theorem adds_loop (A : Mat) (k : Pair) (mu : Bytes) (L : ℕ) :
    Adds T (firstSome (Stock.attempt W.hash 55 A k mu) L) (2 * L) := by
  induction L with
  | zero => exact adds_pure _
  | succ L ih =>
    refine ((adds_attempt Z A k mu).bind (m' := 2 * L) fun x => ?_).mono (by omega)
    cases x
    exacts [ih, (adds_pure _).mono (Nat.zero_le _)]
theorem adds_digest (pk : PK) (m : Bytes) : Adds T (digest W.hash pk m) 2 :=
  (Z.adds _).bind fun _ => (Z.adds _).bind fun _ => adds_pure _
theorem adds_probe (pre : Bytes) (L : ℕ) (a : Rho × Mat) (k : Pair) : Adds T (probeAt W.hash pre L a k) (2 * L + 3) := by
  refine ((adds_sample _).bind fun m => (((adds_digest Z _ m).bind fun mu => adds_loop Z a.2 k mu L).bind (m' := 1)
    fun x => Adds.bind (m := 1) (m' := 0) ?_ fun _ => adds_pure _)).mono (by omega)
  cases x
  exacts [(adds_pure _).mono (Nat.zero_le _), (Z.adds _).bind fun _ => adds_pure _]
end Adds

variable (moment : BallMoment) (zero : BallZero) (fixedC : FixedChallenge) {a : Rho × Mat} {k : Pair} (hk : ShortKey k)
  (light : Light (low (image a.2 k))) (hA : fine a.2 ≤ 1 / 2 ^ 190)
include Z moment zero fixedC hk light hA

theorem loop_fails (mu : Bytes) (L : ℕ) {s : W.env.σ} {n : ℕ} (hs : Few T s n) (hn : n + 2 * L ≤ 2 ^ 80) :
    mean (lawWith W.env.answer (firstSome (Stock.attempt W.hash 55 a.2 k mu) L) s) (fun r => r.1.elim 1 fun σ =>
      val W.env.answer (W.hash σ.ct) r.2 fun o => oneIf (sampleInBall o = 0)) ≤
      .ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189) := by
  induction L generalizing s n with
  | zero => exact (mean_pure ..).trans_le (by simp)
  | succ L ih =>
    rw [firstSome, lawWith_bind, mean_bind]
    refine le_trans (mean_mono_on (g := fun r => (.ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189)) * oneIf (r.1 = none) +
      r.1.elim 0 fun σ => val W.env.answer (W.hash σ.ct) r.2 fun o => oneIf (sampleInBall o = 0)) fun r hr => ?_) ?_
    · have few := adds_attempt Z a.2 k mu s n hs r hr
      obtain ⟨x, s'⟩ := r
      cases x with
      | none =>
        refine (ih few (by omega)).trans ?_
        simp [oneIf]
      | some σ => exact (mean_pure ..).trans_le le_add_self
    · rw [mean_add, mean_mul]
      refine (add_le_add (mul_le_mul_right (attempt_none Z hA hs (by omega) moment fixedC hk light mu) _)
        (attempt_zero Z hA hs (by omega) zero k mu)).trans ?_
      exact step_le (ENNReal.ofReal_le_one.2 (by norm_num)) L

theorem probe_fails (pre : Bytes) {L : ℕ} (lo : 814 ≤ L) (hi : L ≤ 2 ^ 64) {s : W.env.σ} {n : ℕ} (hs : Few T s n)
    (hn : n + (2 * L + 3) ≤ 2 ^ 80) :
    val W.env.answer (probeAt W.hash pre L a k) s (fun v => oneIf (∀ x ∈ v.1, x.c = 0)) ≤ .ofReal 0.443 := by
  have num : (.ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189) : ℝ≥0∞) ≤ .ofReal 0.443 := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := passes_le lo
    have h3 : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
    have h4 : (L : ℝ) * (1 / 2 ^ 189) ≤ 2 ^ 64 * (1 / 2 ^ 189) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : (2 ^ 64 * (1 / 2 ^ 189) : ℝ) ≤ 0.00005 := by norm_num
    linarith
  rw [probeAt, val_sample_bind]
  refine mean_le fun m _ => ?_
  rw [probeOn, Stock.sign, bind_assoc, val_bind]
  refine mean_le fun r hr => ?_
  have few := adds_digest Z _ m s n hs r hr
  rw [val_bind]
  refine le_trans (mean_mono fun r' => ?_) ((loop_fails Z moment zero fixedC hk light hA r.1 L few (by omega)).trans num)
  obtain ⟨x, s'⟩ := r'
  cases x with
  | none => exact val_le fun _ => oneIf_le_one _
  | some σ =>
    simp only [Option.elim, bind_assoc, pure_bind]
    rw [val_bind]
    refine mean_mono fun o => ?_
    rw [val_pure]
    exact oneIf_mono fun h => h _ rfl

theorem probes_fail (pre : Bytes) {L : ℕ} (lo : 814 ≤ L) (hi : L ≤ 2 ^ 64) (m : ℕ) {s : W.env.σ} {n : ℕ} (hs : Few T s n)
    (hn : n + m * (2 * L + 3) ≤ 2 ^ 80) :
    val W.env.answer (each m fun _ => probeAt W.hash pre L a k) s (fun v => oneIf (∀ i, ∀ x ∈ (v i).1, x.c = 0)) ≤
      .ofReal 0.443 ^ m := by
  induction m generalizing s n with
  | zero => exact (val_le fun _ => oneIf_le_one _).trans (pow_zero _).ge
  | succ m ih =>
    rw [each, val_bind]
    rw [Nat.succ_mul] at hn
    refine le_trans (mean_mono_on (g := fun r => .ofReal 0.443 ^ m * oneIf (∀ x ∈ r.1.1, x.c = 0)) fun r hr => ?_) ?_
    · have few := adds_probe Z pre L a k s n hs r hr
      rw [bind_pure_comp, val_map]
      by_cases c : ∀ x ∈ r.1.1, x.c = 0
      · rw [oneIf, if_pos c, mul_one]
        exact le_trans (val_mono fun v => oneIf_mono fun h i => h (Fin.succ i)) (ih few (by omega))
      · exact (val_le (c := 0) fun v => by rw [oneIf, if_neg fun h => c (h 0)]).trans zero_le
    · rw [mean_mul, pow_succ]
      exact mul_le_mul_right (probe_fails Z moment zero fixedC hk light hA pre lo hi hs (by omega)) _
end Common.LowBits
