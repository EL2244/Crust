import Ml87.Common.Tools.Same
-- A copy of `Common.Tools.Coupled` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Couplings with a factor and an error -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Q Q' α β γ α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Every test `F ≤ 1` of `p` is at most `k` times the mean under `p'` of any `F'` that dominates it along `Rel`, plus `ε`. -/
def Coupled (Rel : α → β → Prop) (k ε : ℝ≥0∞) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a, F a ≤ 1) → (∀ a b, Rel a b → F a ≤ F' b) → mean p F ≤ k * mean p' F' + ε

namespace Coupled
variable {Rel Rel' : α → β → Prop} {k k' ε ε' : ℝ≥0∞} {p : PMF α} {p' : PMF β}
end Coupled

/-! ## Two hosts along a whole run -/
/-- **Identical until bad.** Two hosts on one state whose answers agree, from a state that is not bad, on every answer
that leads to a state that is not bad, and under which a bad state stays bad. Then a test of the end under the first host
is at most the same test under the second plus the probability that the second ends bad. -/
theorem mean_lawWith_until_bad {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → ∀ r, ¬ Bad r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q R α) (s : σ) {F : α × σ → ℝ≥0∞}
    (h1 : ∀ r, F r ≤ 1) : mean (lawWith h p s) F ≤ mean (lawWith h' p s) F + mean (lawWith h' p s) fun r => ind (Bad r.2) := by
  rw [← mean_add]
  -- a bad start ends bad under the second host
  have bad_end : ∀ (p : Prog Q R α) s, Bad s → mean (lawWith h' p s) (fun r => F r + ind (Bad r.2)) ≥ 1 := fun p s hs =>
    le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays p hs r hr)).symm.le.trans le_add_self
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b s
  | ask x k ih =>
    by_cases hs : Bad s
    · exact (mean_le_one _ fun r => h1 r).trans (bad_end _ s hs)
    simp only [lawWith, mean_bind]
    let G : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) F
    let G' : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h' (k r.1) r.2) fun r => F r + ind (Bad r.2)
    have hG : ∀ r, ¬ Bad r.2 → G r ≤ G' r := fun r _ => ih r.1 r.2
    have hG1 : ∀ r, Bad r.2 → G r ≤ G' r := fun r b => (mean_le_one _ fun r => h1 r).trans (bad_end _ r.2 b)
    show mean (h x s) G ≤ mean (h' x s) G'
    have e1 : ∀ Φ : R x × σ → ℝ≥0∞, mean (h x s) (fun r => ind (¬ Bad r.2) * Φ r) =
        mean (h' x s) (fun r => ind (¬ Bad r.2) * Φ r) := fun Φ => by
      unfold mean; congr 1; funext r
      by_cases b : Bad r.2
      · simp [ind_neg (not_not.2 b)]
      · rw [agree x s hs r b]
    have e2 : mean (h x s) (fun r => ind (Bad r.2)) = mean (h' x s) (fun r => ind (Bad r.2)) := by
      have a := mean_ind_add_not (h x s) fun r => Bad r.2
      have a' := mean_ind_add_not (h' x s) fun r => Bad r.2
      have c := e1 fun _ => 1
      simp only [mul_one] at c
      rw [c, ← a'] at a
      exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
    calc mean (h x s) G ≤ mean (h x s) (fun r => ind (¬ Bad r.2) * G' r + ind (Bad r.2)) := mean_mono _ fun r _ => by
          by_cases b : Bad r.2
          · rw [ind_neg (not_not.2 b), ind_pos b, zero_mul, zero_add]
            exact mean_le_one _ fun r => h1 r
          · rw [ind_pos b, ind_neg b, one_mul, add_zero]; exact hG r b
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

namespace Env
variable {Q : Type} {R : Q → Type}
end Env
end Common
