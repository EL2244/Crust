import SeedEngine.Proof.PagesCore
import SeedEngine.Proof.PagesEager
/-! Values at points that are drawn when a call first touches the point, and a few means over uniform values. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open SeedEngine.Proof.Pages (filled filled_update filled_some redraw')
open scoped ENNReal
variable {Q P K σ α : Type} {R : Q → Type}

/-- The host that draws the value at the point of a call when it is first needed, and keeps it. -/
def hopsLazy [Fintype K] [Nonempty K] (pt : Q → Option P) (h : (P → K) → (c : Q) → σ → PMF (R c × σ)) (c : Q)
    (u : σ × (P → Option K)) : PMF (R c × σ × (P → Option K)) :=
  match pt c with
  | none => (h (Classical.arbitrary _) c u.1).map fun r => (r.1, r.2, u.2)
  | some i => ((u.2 i).elim (unif K) PMF.pure).bind fun κ =>
      (h (fun _ => κ) c u.1).map fun r => (r.1, r.2, update u.2 i (some κ))

theorem hopsLazy_eq [Fintype K] [Nonempty K] [Fintype (P → K)] {pt : Q → Option P} {h : (P → K) → (c : Q) → σ → PMF (R c × σ)}
    (loc : ∀ c s d d', (∀ i, pt c = some i → d i = d' i) → h d c s = h d' c s) (φ : α → ℝ≥0∞) (D : Prog Q R α) (s : σ)
    (Td : P → Option K) :
    mean (unif (P → K)) (fun d => mean (lawWith (h (filled Td d)) D s) fun r => φ r.1) =
      mean (lawWith (hopsLazy pt h) D (s, Td)) fun r => φ r.1 := by
  induction D using Prog.induction_do generalizing s Td with
  | hp a => simp only [mean_lawWith_pure, mean_const]
  | hs β l f ih =>
    simp only [mean_lawWith_sample_seq, ← ih]
    exact mean_comm _ _ _
  | hc c f ih =>
    simp only [mean_lawWith_call_seq, ← ih]
    have fixed (Td : P → Option K) (d₀ : P → K) (e : ∀ d i, pt c = some i → filled Td d i = d₀ i) :
        mean (unif (P → K)) (fun d => mean (h (filled Td d) c s) fun r =>
          mean (lawWith (h (filled Td d)) (f r.1) r.2) fun r => φ r.1) =
        mean (h d₀ c s) fun r => mean (unif (P → K)) fun d => mean (lawWith (h (filled Td d)) (f r.1) r.2) fun r => φ r.1 := by
      rw [mean_comm (h d₀ c s)]
      exact mean_congr _ fun d _ => by rw [loc c s _ d₀ (e d)]
    unfold hopsLazy
    cases e : pt c with
    | none =>
      simp only [mean_map]
      exact fixed Td _ fun _ i k => by rw [e] at k; cases k
    | some i =>
      simp only [mean_bind, mean_map]
      cases e' : Td i with
      | some κ =>
        simp only [Option.elim_some, mean_pure]
        rw [← e', update_eq_self]
        exact fixed Td (fun _ => κ) fun d j k => by rw [e] at k; cases k; exact filled_some e' d
      | none =>
        simp only [Option.elim_none]
        rw [redraw' (U := fun _ => K) i]
        refine mean_congr _ fun κ _ => ?_
        simp only [filled_update e']
        exact fixed _ (fun _ => κ) fun d j k => by rw [e] at k; cases k; exact filled_some (update_self ..) d

/-- One entry of a uniform tuple is uniform. -/
theorem hops_mean_entry {ι : Type} [Fintype K] [Nonempty K] [Fintype (ι → K)] (k : ι) (f : K → ℝ≥0∞) :
    mean (unif (ι → K)) (fun κ => f (κ k)) = mean (unif K) f := by
  rw [redraw' (U := fun _ => K) k]
  simp only [update_self, mean_const]

/-- A program with no call leaves the host as it is. -/
theorem hops_still {h : (c : Q) → σ → PMF (R c × σ)} {p : Prog Q R α} (hp : p.Calls (fun _ => true) 0) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, r.2 = s := by
  induction p with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) r hb
  | ask x k ih => exact absurd hp.1 (by simp)

end SeedEngine.Specified.Proof
