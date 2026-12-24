import Nunatak.Band.Proof.Protocol.Defs
/-! # Identical until bad, on the states of an invariant

The form of `Common.mean_lawWith_until_bad` in which the two hosts need agree only on the states of an invariant that the
second host keeps while the run is not bad. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}

/-- **Identical until bad, on an invariant.** -/
theorem mean_lawWith_until_bad_inv {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad Inv : σ → Prop}
    (agree : ∀ x s, Inv s → ¬ Bad s → ∀ r, ¬ Bad r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2)
    (inv : ∀ x s, Inv s → ¬ Bad s → ∀ r ∈ (h' x s).support, ¬ Bad r.2 → Inv r.2)
    (p : Prog Q R α) (s : σ) (hs : Inv s) {F : α × σ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p s) F + mean (lawWith h' p s) fun r => ind (Bad r.2) := by
  rw [← mean_add]
  have bad_end : ∀ (p : Prog Q R α) s, Bad s → mean (lawWith h' p s) (fun r => F r + ind (Bad r.2)) ≥ 1 := fun p s hs =>
    le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays p hs r hr)).symm.le.trans le_add_self
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b s hs
  | ask x k ih =>
    by_cases hb : Bad s
    · exact (mean_le_one _ fun r => h1 r).trans (bad_end _ s hb)
    simp only [lawWith, mean_bind]
    let G : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) F
    let G' : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h' (k r.1) r.2) fun r => F r + ind (Bad r.2)
    have hG : ∀ r ∈ (h x s).support, ¬ Bad r.2 → G r ≤ G' r := fun r hr b => by
      have hr' : r ∈ (h' x s).support := by
        rw [PMF.mem_support_iff] at hr ⊢; rwa [← agree x s hs hb r b]
      exact ih r.1 r.2 (inv x s hs hb r hr' b)
    show mean (h x s) G ≤ mean (h' x s) G'
    have e1 : ∀ Φ : R x × σ → ℝ≥0∞, mean (h x s) (fun r => ind (¬ Bad r.2) * Φ r) =
        mean (h' x s) (fun r => ind (¬ Bad r.2) * Φ r) := fun Φ => by
      unfold mean; congr 1; funext r
      by_cases b : Bad r.2
      · simp [ind_neg (not_not.2 b)]
      · rw [agree x s hs hb r b]
    have e2 : mean (h x s) (fun r => ind (Bad r.2)) = mean (h' x s) (fun r => ind (Bad r.2)) := by
      have a := mean_ind_add_not (h x s) fun r => Bad r.2
      have a' := mean_ind_add_not (h' x s) fun r => Bad r.2
      have c := e1 fun _ => 1
      simp only [mul_one] at c
      rw [c, ← a'] at a
      exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
    calc mean (h x s) G ≤ mean (h x s) (fun r => ind (¬ Bad r.2) * G' r + ind (Bad r.2)) := mean_mono _ fun r hr => by
          by_cases b : Bad r.2
          · rw [ind_neg (not_not.2 b), ind_pos b, zero_mul, zero_add]
            exact mean_le_one _ fun r => h1 r
          · rw [ind_pos b, ind_neg b, one_mul, add_zero]; exact hG r hr b
      _ = mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2)) := by
          rw [mean_add, e1, e2]
      _ ≤ mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2) * G' r) := by
          gcongr with r
          refine mean_mono _ fun r _ => ?_
          by_cases b : Bad r.2
          · rw [ind_pos b, one_mul]; exact bad_end _ r.2 b
          · simp [ind_neg b]
      _ = mean (h' x s) G' := by
          rw [← mean_add]; congr 1; funext r
          rw [← add_mul, add_comm, ind_add_ind_not, one_mul]
end Nunatak.Band.Protocol
