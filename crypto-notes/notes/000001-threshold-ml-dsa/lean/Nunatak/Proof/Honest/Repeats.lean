import Nunatak.Proof.Honest.FromStart
import Common.Tools.Prog
/-! # Repeated runs sign

Each run adds one batch, one nonce and one attempt whatever its outcome, so the next run starts at the counts that it names.
A run signs with a chance that reads no part of the state. So the chance of a failure falls by the factor `1 - r` with each run. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_pure)
open scoped ENNReal

variable {M : EtaMac} (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair) (msg : Bytes)

/-- The chance that at most `N` runs from the state `st` sign. -/
def within (N : ℕ) (v : ℕ → Holdings M) (st : State M) : ℝ≥0∞ :=
  mean (fixedLaw H E ((honestRuns (.plain H E) msg N st.batches.length st.nonces.length st.attempts.length v).serve
    (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st)) fun r => mean (law (verdict H a s msg r)) ind

theorem within_le_one (N : ℕ) (v : ℕ → Holdings M) (st : State M) : within R H E p a s piece msg N v st ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ ind_le_one

/-- What is left after the first run, from its output and last state. -/
def afterFirst (N : ℕ) (v : ℕ → Holdings M) (st : State M) (r : Option Sig × State M) : ℝ≥0∞ :=
  r.1.elim (mean (fixedLaw H E ((honestRuns (.plain H E) msg N (st.batches.length + 1) (st.nonces.length + 1)
      (st.attempts.length + 1) fun i => v (i + 1)).serve (@parties M R (.plain H E) ⟨p, false⟩ a s piece) r.2))
      fun r => mean (law (verdict H a s msg r)) ind) fun σ => mean (law (verdict H a s msg (some σ, r.2))) ind

theorem within_succ (N : ℕ) (v : ℕ → Holdings M) (st : State M) : within R H E p a s piece msg (N + 1) v st =
    mean (runLaw R H E p a s piece st (v 0) msg) (afterFirst R H E p a s piece msg N v st) := by
  unfold runLaw
  have e : (honestRuns (.plain H E) msg (N + 1) st.batches.length st.nonces.length st.attempts.length v).serve
      (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st =
      (honestRun (.plain H E) st.batches.length st.nonces.length st.attempts.length (v 0) msg).serve
        (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st >>= fun r =>
        (r.1.elim (honestRuns (.plain H E) msg N (st.batches.length + 1) (st.nonces.length + 1) (st.attempts.length + 1)
          fun i => v (i + 1)) fun σ => pure (some σ)).serve (@parties M R (.plain H E) ⟨p, false⟩ a s piece) r.2 :=
    Prog.serve_bind _ _ _ _
  rw [within, e, fixedLaw_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | σ, st'⟩ := r
  · rfl
  · exact (congrArg (mean · _) (fixedLaw_pure H E (some σ, st'))).trans (mean_pure _ _)

theorem afterFirst_none (N : ℕ) (v : ℕ → Holdings M) (st st' : State M)
    (h : st'.sizes = (st.sizes.1 + 1, st.sizes.2.1 + 1, st.sizes.2.2 + 1)) :
    afterFirst R H E p a s piece msg N v st (none, st') = within R H E p a s piece msg N (fun i => v (i + 1)) st' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  rw [within, e1, e2, e3]
  rfl

theorem within_ge (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (r : ℝ) (st₀ : State M)
    (N : ℕ) : ∀ (v : ℕ → Holdings M) st, (∀ i, r ≤ signsFrom R H E p a s piece st₀ (v i) msg) →
      1 - (1 - r) ^ N ≤ (within R H E p a s piece msg N v st).toReal := by
  induction N with
  | zero => intro v st _; rw [pow_zero, sub_self]; exact ENNReal.toReal_nonneg
  | succ N ih =>
    intro v st hr
    have top : ∀ N (v : ℕ → Holdings M) st, within R H E p a s piece msg N v st ≠ ⊤ := fun N v st =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (within_le_one R H E p a s piece msg N v st)
    have key := run_ge R H E p a s piece st (v 0) msg h1 h2 hsum (afterFirst R H E p a s piece msg N v st)
      (fun m => ind m + ENNReal.ofReal (1 - (1 - r) ^ N) * ind (¬ m)) fun m z hz => by
        obtain ⟨o, st'⟩ := z
        by_cases hm : m
        · have hv := verdict_ending H a s hz
          obtain ⟨σ, e, -⟩ := hz.2.1 hm
          obtain rfl : o = some σ := e
          rw [afterFirst, Option.elim_some, hv, ind_neg (not_not.2 hm), mul_zero, add_zero]
        · obtain rfl : o = none := hz.2.2 hm
          rw [afterFirst_none R H E p a s piece msg N v st st' hz.1, ind_neg hm, ind_pos hm, mul_one, zero_add]
          exact (ENNReal.ofReal_le_iff_le_toReal (top _ _ _)).2 (ih _ st' fun i => hr (i + 1))
    rw [← within_succ R H E p a s piece msg N v st] at key
    simp only [mean_add, mean_mul] at key
    have hri := hr 0
    rw [signsFrom_eq R H E p a s piece _ (v 0) msg h1 h2 hsum] at hri
    have one : (mean (unif NoncePiece) fun x => mean (unif AttemptPiece) fun y => ind (MeetsAt R H p a s piece (v 0) msg x y)) +
        (mean (unif NoncePiece) fun x => mean (unif AttemptPiece) fun y => ind (¬ MeetsAt R H p a s piece (v 0) msg x y)) = 1 := by
      rw [← mean_add]
      simp only [mean_ind_add_not, mean_const]
    generalize (mean (unif NoncePiece) fun x => mean (unif AttemptPiece) fun y =>
      ind (MeetsAt R H p a s piece (v 0) msg x y)) = ρ at key hri one
    generalize (mean (unif NoncePiece) fun x => mean (unif AttemptPiece) fun y =>
      ind (¬ MeetsAt R H p a s piece (v 0) msg x y)) = ρ' at key one
    have t1 : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (one ▸ le_self_add)
    have t2 : ρ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (one ▸ le_add_self)
    have k := ENNReal.toReal_mono (top _ _ _) key
    rw [ENNReal.toReal_add t1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t2), ENNReal.toReal_mul] at k
    have o := congrArg ENNReal.toReal one
    rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_one] at o
    have b : 1 - (1 - r) ^ N ≤ (ENNReal.ofReal (1 - (1 - r) ^ N)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    have n2 : 0 ≤ ρ'.toReal := ENNReal.toReal_nonneg
    have n3 : 0 ≤ (1 - r) ^ N := pow_nonneg (by linarith) N
    have m1 := mul_le_mul_of_nonneg_right b n2
    have m2 := mul_le_mul_of_nonneg_left (show ρ'.toReal ≤ 1 - r by linarith) n3
    rw [pow_succ]
    linarith

/-- **Repeated runs sign.** -/
theorem repeats : Repeats := by
  intro R H E M p a s piece st v msg N r h1 h2 hsum hr
  dsimp only
  rw [signed_eq]
  exact within_ge R H E p a s piece msg h1 h2 hsum r st N v st hr
end Nunatak.Protocol
