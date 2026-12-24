import SeedEngine.Specified.Proof.HopsCore
import Common.Tools.StatDistBind
/-! The step from its hops. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G}

theorem hopsKeys_touch (most : ℕ) (N : Counts) (p m : ℕ) :
    (1 + Y.first.keys) * (N.hashes + p + N.steps + m) + most * (3 * Fintype.card G.Sets * m) ≤ hopsKeys Y most N p m := by
  unfold hopsKeys
  rw [add_mul (1 + Y.first.keys)]
  refine Nat.add_le_add_left ?_ _
  calc most * (3 * Fintype.card G.Sets * m) = 3 * most * Fintype.card G.Sets * m := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem hopsKeys_known (most : ℕ) (N : Counts) (p m : ℕ) :
    (Y.first.keys + most * Fintype.card G.Sets) * (N.hashes + p + N.steps + m) ≤ hopsKeys Y most N p m := by
  unfold hopsKeys
  refine Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_right _ ?_))
  omega

theorem hops_square {a b : ℕ} (h : a ≤ b) : (a : ℝ) ^ 2 / Fintype.card G.Dg ≤ (b : ℝ) ^ 2 / Fintype.card G.Dg := by gcongr

theorem hopsStep_of (ends : HopsEnds) (pages : HopsPages) (known : HopsKnown) (tuples : HopsTuples) : HopsStep := by
  intro G _ Y S X I C F σ k fx st Inv short z fit hs most s₀ h₀ α A N p m hA
  obtain ⟨e₁, e₂, blind, named, counts⟩ := ends G Y S X I C F σ k fx st Inv short fit s₀ h₀ α A
  obtain ⟨c₁, c₂, c₃⟩ := counts N p m hA
  have a := (pages G Y S C F z.most most α _ _ _ c₁ c₃).trans (hops_square (hopsKeys_touch z.most N p m))
  have b := (known G Y S C F z.most most α _ _ c₁ named).trans (hops_square (hopsKeys_known z.most N p m))
  have c := tuples G Y S C F short z.η hs α _ _ c₂ blind
  rw [e₁, e₂]
  refine (statDist_triangle _ _ _).trans ((add_le_add a ((statDist_triangle _ _ _).trans (add_le_add b c))).trans_eq ?_)
  unfold hopsCost
  ring

end SeedEngine.Specified.Proof
