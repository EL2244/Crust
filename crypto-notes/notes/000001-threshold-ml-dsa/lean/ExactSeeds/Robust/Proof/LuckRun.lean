import Common.Tools.Law
/-! Programs that make one marked call at most, where other calls keep a part of the state. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common
open scoped ENNReal
variable {Q α σ κ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {o : Q → Bool} {π : σ → κ}

/-- With no marked call, the part stays. -/
theorem part_stays (keep : ∀ z s, o z = false → ∀ r ∈ (h z s).support, π r.2 = π s) (c : p.Calls o 0) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, π r.2 = π s := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (c b) s r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have q : o x = false := by simpa using c.1
    exact (ih _ (by simpa [q] using c.2 _) _ r hb).trans (keep x s q y hy)
/-- With one marked call at most, a bound for each marked call holds for the run. -/
theorem one_marked (keep : ∀ z s, o z = false → ∀ r ∈ (h z s).support, π r.2 = π s) (c : p.Calls o 1) {φ : κ → ℝ≥0∞} {t : κ}
    {e : ℝ≥0∞} (h₀ : φ t ≤ e) (h₁ : ∀ z s, o z = true → π s = t → mean (h z s) (fun r => φ (π r.2)) ≤ e) (s : σ) (hs : π s = t) :
    mean (lawWith h p s) (fun r => φ (π r.2)) ≤ e := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).le.trans (hs ▸ h₀)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (c b) s hs)
  | ask x k ih =>
    refine (mean_bind _ _ _).le.trans ?_
    cases q : o x
    · exact mean_le _ fun w hw => ih _ (by simpa [q] using c.2 _) _ ((keep x s q w hw).trans hs)
    · refine (mean_mono _ fun w _ => mean_le _ fun r hr => ?_).trans (h₁ x s q hs)
      rw [part_stays keep (by simpa [q] using c.2 _) _ r hr]
end ExactSeeds.Robust.Proof.Setup.Luck
