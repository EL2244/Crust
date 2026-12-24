import RimeCapped.Levers.Proof.Rejection.Claims
import RimeCapped.Levers.Proof.BasicsGrid
/-! # The readings at the signer's share, centre and shift -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat}

theorem one_le_e1 (F : Fit ρ κ) : 1 ≤ κ.e1 := by
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := F.smoothing
  rw [Choice.e1, le_div_iff₀ (by linarith [show (1 / 2 ^ 30 : ℝ) < 1 by norm_num])]; linarith
theorem index_full (x : Pair) (accept : ℝ → PMF Bool) (I : ρ.Places) : (·.2.1) <$> full A I = (exactReads A x accept).index :=
  ext_mean fun φ => by simp [full, exactReads]

/-- The four readings of an exact nonce. -/
structure Signer (ρ : Row) (κ : Choice) (A : Mat) : Prop where
  index : ∀ x accept, Within κ.e1 (exactReads A x accept).index (unif ρ.Index)
  kept : ∀ x accept (k : ρ.Index) I r, (exactReads A x accept).finer k I (some r) ≤ .ofReal κ.e1 * idealFiner k I (some r)
  finer : ∀ x accept (k : ρ.Index) I, Within (1 + 2 ^ 22 * (κ.e1 - 1)) ((exactReads A x accept).finer k I) (idealFiner k I)
  coset : ∀ (k : ρ.Index) I r, idealFiner k I (some r) ≠ 0 →
    (fun v => (v.1.1, v.1.2 + r)) <$> given (full A I) (·.2 = (k, some r)) = onCoset 0 A 0 I (point k + modq r)
  top : ∀ (k : ρ.Index) I r, idealFiner k I (some r) ≠ 0 →
    ((·.2.1) <$> given (full A I) fun v => low v.2.1 = low k ∧ (∀ p ∈ I.1, v.2.1 p = k p) ∧ v.2.2 = some r) k ≤
      .ofReal (κ.e1 ^ 4 * 16 ^ (ρ.nR - 1536 : ℤ))
theorem full_eq (I : ρ.Places) : full A I =
    (sure (ρ.coarse 0 ρ.Ns A 0 0)).bind fun y => (y, index (image A y - 0), ·) <$> finer 0 A 0 0 y I := by
  simp only [sub_zero]; rfl
theorem signer_of (h : Readings) (F : Fit ρ κ) (G : Good ρ κ A) : Signer ρ κ A := by
  have H (I : ρ.Places) := h ρ κ F A G (0, ρ.Ns) List.mem_cons_self 0 0 I
  obtain ⟨I₀⟩ := places_nonempty F.sizes.2.2.1
  refine ⟨fun x accept => ?_, fun x accept k I r => ?_, fun x accept k I => ?_, fun k I r hr => ?_, fun k I r hr => ?_⟩
  · rw [← index_full x accept I₀, full_eq]; exact (H I₀).1.2.2.2
  · rw [exactReads]; dsimp only; rw [full_eq]; exact (((H I).2.1 k).1 r).1
  · rw [exactReads]; dsimp only; rw [full_eq]; exact ((H I).2.1 k).2
  · rw [full_eq, ← add_zero (point k + modq r)]; exact (H I).2.2.1 k r hr
  · rw [full_eq]; exact (H I).2.2.2 k r hr
end RimeCapped.Levers.Reject
