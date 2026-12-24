import Ml87.Glaze.Centred.Proof.Joined.Main
import Ml87.Glaze.Centred.Statement.AllRuns
-- A copy of `Glaze.Centred.Proof.Joined.AllRuns` at the constants of ML-DSA-87.
/-! # The bound in numbers with no clause on runs -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Joins
open Finset hiding image
set_option exponentiation.threshold 600

attribute [local irreducible] unseeded₀ secretLoss reduce total forgery Law.Calls forging lattices bound advantages primitiveTerms client in
theorem allRuns : AllRuns := by
  intro reciprocal root start ρ row fixed L _ Qa Qs k qM n a s tot π _ C U Qr R R₀ _ j cap Φ r A m q sub hB hA qr hr hm hq tag A'
  have ready : Ready (L.setting ρ.cut) ρ.passes (keyed n).unnamed :=
    ready_of Centred.listSound Centred.weightsServe Heavy.specifies row fixed L a s (tot.trans (by norm_num))
  have meets := code_meets Fixed.Main.codeMeets ready.sized start le_rfl
  have fine := finer.trans (by norm_num : (2⁻¹ ^ 44 : ℝ) ≤ 2⁻¹ ^ 42)
  have main := Main.noClause (L.setting ρ.cut) π _ _ _ C U n Qr R R₀ j cap Φ r A m q ready (by positivity) fine meets sub hB hA
  obtain ⟨-, c₁⟩ := toCoins (L.setting ρ.cut) π _ _ C n Qr R R₀ cap Φ r A m q ready.row.1 ready.sized (few ready.row.1 sub) hB hA
  obtain ⟨-, c₀⟩ := oneSecret (L.setting ρ.cut) π _ _ C n Qr R R₀ _ c₁
  have low := le_trans ENNReal.toReal_nonneg (Main.unforged (L.setting ρ.cut) π.toPrimitives _ _ _ C U n Qr R₀ R₀ j _ ready (by positivity) fine meets sub c₀).1
  have one : (1 : ℝ) ≤ R₀ := by exact_mod_cast NeZero.one_le
  have N := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row
  refine (main.trans_eq (total_split ..)).trans (last (OnEngine.Main.wireSmallTerms _ Φ r m q hr hm hq tag) one
    (mul_le_mul_of_nonneg_right (OnEngine.Main.smallTerms r hr 0 (by norm_num)).1 (add_nonneg (by unfold secretLoss; positivity) low)) ?_)
  unfold bound
  refine add_le_add (secretLoss_le N tot) ?_
  exact add_le_add (add_le_add_right (generationLoss_le N one (by linarith) tot) _) (mul_le_mul_of_nonneg_left
    (add_le_add (nameLoss_le tot) (redrawn_le (n := (keyed n).unnamed) _ (honest_le ready.row.1 C) tot a qr le_rfl rfl)) (by positivity))

end Glaze.Game.Generated.Engined
