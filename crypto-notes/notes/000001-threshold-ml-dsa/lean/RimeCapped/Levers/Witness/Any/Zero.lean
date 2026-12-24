import RimeCapped.Levers.Witness.Any.Wins
import RimeCapped.Levers.Witness.ZeroPath
import RimeCapped.Witness.Any.Zero
/-! # The key 0, and a guess at it -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Real Common Levers.Row
open RimeCapped.Any.Wit (real_zero' nearest_zero' zero_gauss₂ mean_pos)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {κ : Choice} {ℓ : ℕ}

theorem piece_zero (U) : (Key.of 0 0 : Key G).piece U = 0 := rfl
theorem estimate_zero (X) : (Key.of 0 0 : Key G).estimate X = 0 := by simp [Key.of]
theorem rest_zero (i : Party G) (S : Signers G) : (Key.of 0 0 : Key G).rest i S = 0 := by
  simp only [Key.rest, piece_zero, estimate_zero, real_zero', smul_zero, sum_const_zero, sub_zero]
/-- On grid pieces the exact laws can give the key 0. -/
theorem zero_exact (F : Fit G κ ℓ) (h : G.stock = false) : 0 ∈ (exactPiece G).support ∧ ∀ X : Group G, 0 ∈ (exactNoise G #X.1).support := by
  obtain ⟨s1, s2, g, -⟩ := F.widths
  refine ⟨?_, fun X => ?_⟩
  · rw [exactPiece, h, if_neg Bool.false_ne_true]; exact zero_gauss₂ (by positivity) (by positivity)
  · have v := (F.sizes.2.2 _ X.2).2.2; exact zero_gauss₂ (by positivity) (by positivity)
/-- If the check passes the rest 0 on one sample of a fit challenge, all checks pass and the guess 0 wins with positive chance. -/
theorem zero_live (F : Fit G κ ℓ) (h : G.stock = false) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0)
    {y : G.ρ.Places × Challenge} (fit : y.2 + G.ρ.fixed ∈ fits G.ρ) (check : G.check 0 fun _ => some y) : ∃ D : Draws G, D.Near κ ∧
      (0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)) ∧ ∀ msg w, 0 < chance D w (guess D 0 msg) := by
  obtain ⟨D, near, -, -, key, checks, -⟩ := samplers_strong G κ k₁ k₂ k₃ k₄ ∅
  have k : (Key.of 0 0 : Key G) ∈ D.key.support := key 0 0 (fun _ => (zero_exact F h).1) (zero_exact F h).2
  have s := checks (fun _ _ => some y) fun _ _ => ⟨y, rfl, fit⟩
  have p : (Key.of 0 0 : Key G).Passes fun _ _ => some y := fun i _ S _ => (rest_zero i S).symm ▸ check
  refine ⟨D, near, mean_pos k (mean_pos s (by rw [ind_pos p]; exact zero_lt_one)), fun msg w => lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_) (wins G D w 0 msg).1⟩
  · exact (mean_pos k (mean_pos s (by rw [ind_pos ⟨rfl, p⟩]; exact zero_lt_one))).ne'
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)
end RimeCapped.Levers.Any.Wit
