import Ml87.Glaze.Common.Ladder.Proof.OneOracle
import Ml87.Glaze.Common.Tools.ChallengeLaw
-- A copy of `Common.Ladder.Proof.OracleLaw` at the constants of ML-DSA-87, with a sharper bound on the bytes that SampleInBall reads.
/-! # Changing the distribution of a random oracle's answers costs their distance once for each call -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

theorem lazy_le_add (ν ν' : (z : Z) → PMF (V z)) {δ : ℝ≥0∞} (hδ : ∀ z, excess (ν z) (ν' z) ≤ δ) (p : Prog Z V α) {n : ℕ}
    (hp : Law.Calls (fun _ => true) p n) (T : (z : Z) → Option (V z)) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (lazy ν p T) g ≤ mean (lazy ν' p T) g + n * δ := by
  induction p generalizing n T with
  | ret a => exact le_self_add
  | draw p k ih =>
    rw [lazy, lazy, mean_bind, mean_bind, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b (hp b hb) T
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.1; simp at this; omega⟩
    have hk : ∀ v, Law.Calls (fun _ => true) (k v) n := fun v => by simpa using hp.2 v
    cases h : T x with
    | some v =>
      rw [lazy_ask_some _ _ h, lazy_ask_some _ _ h]
      exact (ih v (hk v) T).trans (by gcongr; exact Nat.le_succ n)
    | none =>
      rw [lazy_ask_none _ _ h, lazy_ask_none _ _ h, mean_bind, mean_bind]
      refine (mean_mono _ fun v _ => ih v (hk v) _).trans ?_
      rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (n * δ), ← add_assoc]
      gcongr
      exact (mean_le_add_excess _ _ fun v => mean_le_one _ hg).trans (by gcongr; exact hδ x)
theorem pr_random_le (ν ν' : (z : Z) → PMF (V z)) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z, statDist (ν z) (ν' z) ≤ ε)
    (p : Prog Z V Prop) {n : ℕ} (hp : Law.Calls (fun _ => true) p n) : (Env.random ν).Pr p ≤ (Env.random ν').Pr p + n * ε := by
  rw [pr_random, pr_random, win_random, win_random]
  refine toReal_le_add_ofReal (mean_ne_top _ ind_le_one) (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact lazy_le_add ν ν' (fun z => excess_le_ofReal (h z)) p hp _ ind_le_one
theorem stmsisOne_le {κ κ' : PMF Chal} {ε : ℝ} (h : statDist κ κ' ≤ ε) (ζ n : ℕ) (B)
    (hB : ∀ A t, Law.Calls (fun _ => true) (B A t) n) : stmsisOne κ ζ B ≤ stmsisOne κ' ζ B + (n + 1) * ε := by
  have := pr_random_le (fun _ : Point => κ) (fun _ => κ') ((statDist_nonneg _ _).trans h) (fun _ => h) (n := n + 1)
    (do let A ← sample (unif Mat); let t ← sample (unif (Vec 8 Fq)); let (mu, u, z, c) ← B A t
        pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)) = c))
    (by rw [sample_bind]; intro A _; beta_reduce; rw [sample_bind]; intro t _
        exact calls_bind (hB A t) fun ⟨mu, u, z, c⟩ => ⟨le_rfl, fun _ => trivial⟩)
  rwa [Nat.cast_succ] at this
section
open Challenge Finset
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball Ball Challenge.sampleInBall sampleInBall
/-- The bytes run out with chance at most `2^-331`. -/
theorem runs_out' : mean (unif Out) (fun o => ind ¬ Suffices o) ≤ 1 / 2 ^ 331 := by
  have := mean_count fun s => Challenge.sampleInBall s = none
  simp only [Suffices, ne_eq, not_not, this, count_fail]
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm (2 ^ 331 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have h : 256 ^ 8 * failCount 248 (List.range' 196 60) * 2 ^ 331 ≤ 256 ^ 256 := by
    rw [mul_assoc, show 256 ^ 256 = 256 ^ 8 * 256 ^ 248 by rw [← pow_add]]
    exact Nat.mul_le_mul_left _ (by rw [failCount_eq_dp]; decide +kernel)
  exact_mod_cast h
/-- The challenge lies within `2^-331` of the uniform distribution on the challenge set. -/
theorem excess_ballLaw' : excess (PMF.uniformOfFinset Ball Ball_nonempty) ballLaw ≤ 1 / 2 ^ 331 := by
  have hb0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  set bad := mean (unif Out) fun o => ind ¬ Suffices o
  have point (c) : PMF.uniformOfFinset Ball Ball_nonempty c - ballLaw c ≤
      bad * PMF.uniformOfFinset Ball Ball_nonempty c := by
    by_cases hc : c ∈ Ball
    · rw [PMF.uniformOfFinset_apply_of_mem _ hc, tsub_le_iff_left, ballLaw_apply]
      have h1 : mean (unif Out) (fun o => ind (Suffices o ∧ sampleInBall o = c)) =
          (mean (unif Out) fun o => ind (Suffices o)) * (#Ball : ℝ≥0∞)⁻¹ := by
        rw [← mass_suffices hc, mul_assoc, ENNReal.mul_inv_cancel hb0 (by simp), mul_one]
      calc _ = ((mean (unif Out) fun o => ind (Suffices o)) + bad) * (#Ball : ℝ≥0∞)⁻¹ := by
            rw [mean_ind_add_not, one_mul]
        _ ≤ _ := by
            rw [add_mul, ← h1]
            exact add_le_add (mean_mono _ fun _ _ => ind_mono And.right) le_rfl
    · rw [PMF.uniformOfFinset_apply_of_notMem _ hc]; simp
  refine (ENNReal.tsum_le_tsum point).trans ?_
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  exact runs_out'
theorem statDist_ballLaw : statDist ballLaw (PMF.uniformOfFinset Ball Ball_nonempty) ≤ 1 / 2 ^ 331 := by
  rw [statDist_comm]
  simpa using statDist_le_toReal (by simp) excess_ballLaw'
end
theorem uniform_of_nonempty (s : Finset Chal) (hs : s.Nonempty) :
    (if h : s.Nonempty then PMF.uniformOfFinset s h else pure 0) = PMF.uniformOfFinset s hs := dif_pos hs
theorem uniformBall_eq : uniformBall = PMF.uniformOfFinset Ball Ball_nonempty := uniform_of_nonempty Ball _
theorem uniform_ball : UniformBall := by
  have near : statDist ballLaw uniformBall ≤ 1 / 2 ^ 331 := by rw [uniformBall_eq]; exact statDist_ballLaw
  refine ⟨near, le_card_Ball, fun o => ⟨natAbs_sampleInBall_le o, sum_natAbs_sampleInBall o⟩, fun ζ n B hB => ?_⟩
  have := stmsisOne_le near ζ n B hB
  rwa [mul_one_div] at this
set_option exponentiation.threshold 600 in
theorem published : Published := by
  refine ⟨fun n B h => ?_, by unfold oracleLoss; norm_num⟩
  obtain ⟨o1, o2⟩ := oneOracle 769537 n B (by norm_num) h
  have o3 := uniform_ball.2.2.2 769537 (n + 2) _ o2
  refine ⟨?_, o2⟩
  unfold oracleLoss stmsisPublished World.stmsis87
  push_cast at o3
  rw [add_assoc (n : ℝ) 2 1, show (2 : ℝ) + 1 = 3 by norm_num] at o3
  exact o1.trans ((add_le_add_left o3 _).trans_eq ((add_assoc ..).trans (congrArg _ (add_comm ..))))
end Common.Ladder
