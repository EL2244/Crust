import LowerBounds.Cheaters.Proof.Choice
/-! # Witnesses for free choices

`tight`: the premise is met with any `π`, and the bound holds with equality: honest code picks `true` with chance `π`,
the cheater always does, and the judge names the party when it sees `true`.

`seed_needed`: the choice must be fresh given what the judge reads. If a committed seed that the judge reads fixes it,
honest code still picks `true` with chance one half overall, yet a judge that compares choice and seed never names the
honest party and names the cheater with chance one half. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common
open scoped ENNReal

/-- A coin that shows `true` with chance `π`. -/
def flip (π : ℝ≥0∞) (hπ : π ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then π else 1 - π) (by simp [add_tsub_cancel_of_le hπ])

theorem tight (π : ℝ≥0∞) (hπ : π ≤ 1) :
    (∀ _ : Unit, π ≤ flip π hπ true) ∧
    chance (session (PMF.pure ()) (fun _ => flip π hπ) fun _ v => PMF.pure v) (· = true) = π ∧
    chance (session (PMF.pure ()) (fun _ => PMF.pure true) fun _ v => PMF.pure v) (· = true) = 1 := by
  refine ⟨fun _ => by simp [flip], ?_, ?_⟩
  · simp only [chance, session, mean_bind, mean_pure]
    unfold mean
    rw [tsum_fintype, Fintype.sum_bool]
    simp [flip, ind]
  · simp [chance, session, ind]

theorem seed_needed :
    chance (session (unif Bool) (fun w => PMF.pure w) fun w v => PMF.pure (v ≠ w)) id = 0 ∧
    chance (session (unif Bool) (fun _ => PMF.pure true) fun w v => PMF.pure (v ≠ w)) id = 2⁻¹ ∧
    mean (unif Bool) (fun w => ind (w = true)) = 2⁻¹ := by
  refine ⟨by simp [chance, session, ind], ?_, ?_⟩
  · simp only [chance, session, mean_bind, mean_pure, mean_unif, Fintype.sum_bool]; simp [ind]
  · simp only [mean_unif, Fintype.sum_bool]; simp [ind]

end LowerBounds.Cheaters
