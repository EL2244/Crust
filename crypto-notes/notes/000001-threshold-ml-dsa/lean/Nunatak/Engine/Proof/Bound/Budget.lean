import Common.Tools.Law
/-! # A potential with budgets

The chance of a bad event along a run, by a potential that may read the calls of each class that are left: if no answer
raises the potential in the mean once the class counts of the call are spent, the potential at the start bounds the mean of
any value below it at the end. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common
open scoped ENNReal

variable {Q σ α ι : Type} {R : Q → Type}

/-- The counts left after a call: each class's count less the call's mark in it. -/
def spend (c : ι → Q → Bool) (n : ι → ℕ) (x : Q) : ι → ℕ := fun i => n i - (c i x).toNat

/-- **A potential with budgets.** Let each class `i` of calls be marked by `c i`, and let the program make at most `n i`
calls of class `i` on each path. Let `Inv` be kept by each answer, and let no answer raise the potential `Ψ` in the mean
once the call's marks are spent, on states of `Inv`. Then the mean of any `Φ` below `Ψ` at the end is at most the potential
at the start. -/
theorem mean_lawWith_le_budgets (h : (x : Q) → σ → PMF (R x × σ)) (c : ι → Q → Bool) (Inv : σ → Prop)
    (Ψ : (ι → ℕ) → σ → ℝ≥0∞) (Φ : σ → ℝ≥0∞) (hΦ : ∀ n s, Inv s → Φ s ≤ Ψ n s)
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s n, Inv s → (∀ i, (c i x).toNat ≤ n i) → mean (h x s) (fun r => Ψ (spend c n x) r.2) ≤ Ψ n s)
    (p : Prog Q R α) {n : ι → ℕ} (hp : ∀ i, Law.Calls (c i) p (n i)) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) (fun r => Φ r.2) ≤ Ψ n s := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans (hΦ n s hs)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (fun i => hp i b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Φ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ (spend c n x) r.2 :=
        mean_mono _ fun r hr => ih r.1 (fun i => (hp i).2 r.1) (hi x s hs r hr)
      _ ≤ Ψ n s := hh x s n hs fun i => (hp i).1

/-- The same with one class: the form of `mean_lawWith_le_calls` with a potential that reads the count left. -/
theorem mean_lawWith_le_budget (h : (x : Q) → σ → PMF (R x × σ)) (c : Q → Bool) (Inv : σ → Prop)
    (Ψ : ℕ → σ → ℝ≥0∞) (Φ : σ → ℝ≥0∞) (hΦ : ∀ n s, Inv s → Φ s ≤ Ψ n s)
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s n, Inv s → (c x).toNat ≤ n → mean (h x s) (fun r => Ψ (n - (c x).toNat) r.2) ≤ Ψ n s)
    (p : Prog Q R α) {n : ℕ} (hp : Law.Calls c p n) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) (fun r => Φ r.2) ≤ Ψ n s :=
  mean_lawWith_le_budgets (ι := Unit) h (fun _ => c) Inv (fun n s => Ψ (n ()) s) Φ (fun n s hs => hΦ (n ()) s hs) hi
    (fun x s n hs hn => hh x s (n ()) hs (hn ())) p (n := fun _ => n) (fun _ => hp) hs

end Nunatak.Engine.Bound
