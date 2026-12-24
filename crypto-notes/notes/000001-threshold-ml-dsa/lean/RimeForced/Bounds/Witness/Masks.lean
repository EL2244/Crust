import RimeForced.Bounds.Proof.Masks
/-! # Masks give pairs: witness and control -/
noncomputable section
namespace RimeForced.Bounds.Witness
open Common

/-- Masks of 1,792 values and residues of six values, modulo `p' = 2^20 - 3`. -/
abbrev Mask : Type := Fin 1792 → ZMod 1048573
abbrev Residue : Type := Fin 6 → ZMod 1048573

/-- The two responses, on unmasked parts `y` and `y'`, and the two sketches under a map `X`. -/
def shown (X : Mask →+ Residue) (y y' : Mask) (a b : Mask × Residue) : PMF ((Mask × Mask) × Residue × Residue) :=
  pure ((y + a.1, y' - b.1), X a.1 + a.2, X b.1 + b.2)

/-- At these sizes (masks as in section 5 of proofs/rime-earned.md), the responses sum to a value that is off by `ζ` and the sketches differ by `X ζ`, and a judge
that reads them all sees one distribution in both worlds. -/
theorem pair_marked (X : Mask →+ Residue) (y y' ζ : Mask) : worldA (shown X y y') ζ = worldB (shown X y y') ζ ∧
    ∀ v ∈ (worldA (shown X y y') ζ).support, v.1.1 + v.1.2 = y + y' + ζ ∧ v.2.1 - v.2.2 = X ζ := by
  refine ⟨(masksGivePairs _ _ _ _ _).1, fun v hv => ?_⟩
  obtain ⟨m, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain ⟨b, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
  exact ⟨by dsimp only; abel, by dsimp only; rw [map_add]; abel⟩

/-- Control: let the key open, so that the judge also reads the true mask and residue. If `X ζ` is not zero, the sketch of `i`
differs from the one that the key gives in world A, and never in world B. -/
theorem opened_names (X : Mask →+ Residue) (y y' ζ : Mask) (h : X ζ ≠ 0) :
    (do let m ← unif Mask; let b ← unif Residue; let v ← shown X y y' (m + ζ, b) (m, b); pure (v.2.1 ≠ X m + b) : PMF Prop) =
      pure True ∧
    (do let m ← unif Mask; let b ← unif Residue; let v ← shown X y y' (m, b) (m - ζ, b); pure (v.2.1 ≠ X m + b) : PMF Prop) =
      pure False := by
  constructor <;> refine ext_mean fun g => ?_ <;> simp [shown, h]

end RimeForced.Bounds.Witness
