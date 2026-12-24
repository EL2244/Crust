import Quantum.Lift.Statement.Seeds
import Quantum.Lift.Proof.Recipe
/-! # The recipe under a matrix that the seed fixes: proof -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Common.KeyOnly Function
open scoped ENNReal

theorem nmaWith_le (W : World) (c : W.Consistent) (m χ) (B : KeyOnly W) : ({ W with matrix := m } : World).nma true χ 55 B ≤
    ({ W with matrix := m } : World).mlwe χ (toMlwe W true 55 B) + ({ W with matrix := m } : World).stmsis65 (toStmsis W true B) :=
  (keyOnlyForgery { W with matrix := m } true χ 55 B).1 c
theorem nmaOn_le (seeds) (χ : PMF Pair) (B : (Rho × Mat) × Vec 6 Fq → Prog Bytes (fun _ => Out) (Bytes × Sig)) :
    (romOn seeds).nma true χ 55 B ≤ latticeOn seeds χ B := nmaWith_le .rom worlds.1.1 (sample seeds) χ B
theorem recipeOnSeeds : RecipeOnSeeds := by
  intro F C seeds χ good stages κ y A enc q d h N w light sends c B
  refine ⟨(recipeQuantum F C χ good [] 0 1 A enc q d h N w light sends c).1, fun ok close hκ ratio hε hy le => ?_⟩
  have := any_matrix F C seeds χ good stages κ y (A.shadow ()) (sharp q d h) N w ok close hκ ratio hε light sends
    (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hy (le_trans (by gcongr; exact nmaOn_le seeds χ B) le)
  simpa only [Near, sharp, Gains.quantum, Nat.cast_one, one_mul] using this
theorem seedFixes : SeedFixes := by
  intro E key χ' κ fixes ratio
  have h := ratio.mean_le fun k : Key => ind (k.1.2 = E k.1.1)
  have l : Common.mean key (fun k => ind (k.1.2 = E k.1.1)) = 1 :=
    (Common.mean_congr _ fun k hk => ind_pos (fixes k hk)).trans (Common.mean_const ..)
  have r : Common.mean (ideal χ') (fun k => ind (k.1.2 = E k.1.1)) = (Fintype.card Mat : ℝ≥0∞)⁻¹ := by
    show Common.mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ = _
    simp only [Common.mean_bind, Common.mean_pure, Common.mean_const]
    rw [mean_unif_prod]
    refine (Common.mean_congr _ fun rho _ => ?_).trans (Common.mean_const ..)
    exact (mean_ind_eq (unif Mat) (E rho)).trans (PMF.uniformOfFintype_apply _)
  rw [l, r, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul] at h
  exact h
end Quantum.Lifting
