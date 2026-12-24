import Common.Ladder.Proof.OneOracle
import Common.Tools.ChallengeLaw
/-! # Changing the distribution of a random oracle's answers costs their distance once for each call -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

theorem lazy_le_add (ν ν' : (z : Z) → PMF (V z)) {δ : ℝ≥0∞} (hδ : ∀ z, excess (ν z) (ν' z) ≤ δ) (p : Prog Z V α) {n : ℕ}
    (hp : p.Calls (fun _ => true) n) (T : (z : Z) → Option (V z)) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (lazy ν p T) g ≤ mean (lazy ν' p T) g + n * δ := by
  induction p generalizing n T with
  | ret a => exact le_self_add
  | draw p k ih =>
    rw [lazy, lazy, mean_bind, mean_bind, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hp b) T
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.1; simp at this; omega⟩
    have hk : ∀ v, (k v).Calls (fun _ => true) n := fun v => by simpa using hp.2 v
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
    (p : Prog Z V Prop) {n : ℕ} (hp : p.Calls (fun _ => true) n) : (Env.random ν).Pr p ≤ (Env.random ν').Pr p + n * ε := by
  rw [pr_random, pr_random, win_random, win_random]
  refine toReal_le_add_ofReal (mean_ne_top _ ind_le_one) (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact lazy_le_add ν ν' (fun z => excess_le_ofReal (h z)) p hp _ ind_le_one
theorem stmsisOne_le {κ κ' : PMF Chal} {ε : ℝ} (h : statDist κ κ' ≤ ε) (ζ n : ℕ) (B)
    (hB : ∀ A t, (B A t).Calls (fun _ => true) n) : stmsisOne κ ζ B ≤ stmsisOne κ' ζ B + (n + 1) * ε := by
  have := pr_random_le (fun _ : Point => κ) (fun _ => κ') ((statDist_nonneg _ _).trans h) (fun _ => h) (n := n + 1)
    (do let A ← sample (unif Mat); let t ← sample (unif (Vec 6 Fq)); let (mu, u, z, c) ← B A t
        pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)) = c))
    (by rw [sample_bind]; intro A; beta_reduce; rw [sample_bind]; intro t
        exact calls_bind (hB A t) fun ⟨mu, u, z, c⟩ => ⟨le_rfl, fun _ => trivial⟩)
  rwa [Nat.cast_succ] at this
theorem uniform_of_nonempty (s : Finset Chal) (hs : s.Nonempty) :
    (if h : s.Nonempty then PMF.uniformOfFinset s h else pure 0) = PMF.uniformOfFinset s hs := dif_pos hs
theorem uniformBall_eq : uniformBall = PMF.uniformOfFinset Ball Ball_nonempty := uniform_of_nonempty Ball _
theorem uniform_ball : UniformBall := by
  have near : statDist ballLaw uniformBall ≤ 1 / 2 ^ 400 := by rw [uniformBall_eq]; exact statDist_ballLaw
  refine ⟨near, le_card_Ball, fun o => ⟨natAbs_sampleInBall_le o, sum_natAbs_sampleInBall o⟩, fun ζ n B hB => ?_⟩
  have := stmsisOne_le near ζ n B hB
  rwa [mul_one_div] at this
end Common.Ladder
