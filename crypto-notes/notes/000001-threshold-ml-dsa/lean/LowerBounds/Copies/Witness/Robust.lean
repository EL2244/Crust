import LowerBounds.Copies.Proof.RobustSessions
import LowerBounds.Copies.Proof.RobustTwin
import LowerBounds.Copies.Witness.Controls
/-! # Witnesses and controls for robust signing -/
noncomputable section
namespace LowerBounds.Copies.Robust
open Classical Common Finset

/-- The rule that lists all parties that were not held in the last stage. -/
def free (N : ℕ) (h : List (Finset (Fin N))) : Finset (Fin N) := (h.getLastD ∅)ᶜ

theorem free_opens (N f R : ℕ) : Opens N f R (free N) := fun H hH i => by
  rcases i with _ | i
  · simp [listOf, free]
  · have e : listOf (free N) H (i + 1) = (H i)ᶜ := by simp [listOf, free, List.range_succ]
    refine ⟨by rw [e, card_compl, Fintype.card_fin]; have := hH i; omega, fun k hk _ => ?_⟩
    have := owes_sub (R := R) (L := listOf (free N) H k) H k (i - k)
    rw [show k + (i - k) = i by omega] at this
    rw [e, show i + 1 - k = i - k + 1 by omega]
    exact disjoint_compl_left.mono_right this

/-- At 25 parties this rule is driven to 8,748 sessions of 19 rounds, and to no more than 9 sessions of one round. -/
theorem long_and_short : Forces 25 8 19 8748 (free 25) ∧ ¬ Forces 25 8 1 10 (free 25) :=
  ⟨longSessions.2.2.2 _ (free_opens _ _ _), fun h => absurd (oneRoundSessions _ _ _ _ (free_opens _ _ _) h) (by norm_num)⟩

/-- Two copies of a record that fixes the nonce meet the premises of `TwoSets` with `φ = 1`. -/
theorem copies_serve (ℓ : ℕ) (s : Vec ℓ ℤ) (y : Vec ℓ Fq) (c : Fin 256 → ℤ) (hc : ∑ k, |c k| ≤ 49) (i : Bool) :
    (Controls.stored ℓ s y).Serves {i} (fun _ _ => c) 0 2 i fun _ => 1 := by
  have e : ∀ ω, (Controls.stored ℓ s y).lone (Prepared.sets {i} ∅) (fun _ _ _ => c) 0 2 i ω =
      PMF.pure (some (c, y + scale c (modq s))) := fun ω => by
    cases i <;> simp [Prepared.lone, Controls.stored, Net.run, Net.tick, PMF.pure_map, Worlds.heard, Worlds.alone,
      Prepared.sets]
  refine ⟨fun ω => by simp [Prepared.among, e], fun ω c' z h => ?_⟩
  rw [e, PMF.mem_support_pure_iff] at h
  cases h; exact ⟨hc, rfl⟩

/-- One restart more than the bound allows breaks the votes: at `N = 25` and `τ = 17`, 8 corrupt parties are borne, and 8 with
one restart are not. -/
theorem one_restart : Tied (8 + 0) 1 {E : Finset (Fin 25) | #E = 17} ∧ ¬ Tied (8 + 1) 1 {E : Finset (Fin 25) | #E = 17} :=
  ⟨(allQuorums 25 17 _ (by norm_num)).2 (by norm_num), fun h => absurd ((allQuorums 25 17 _ (by norm_num)).1 h) (by norm_num)⟩
end LowerBounds.Copies.Robust
