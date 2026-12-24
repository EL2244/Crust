import Freshet.Proof.Core.HopEAsm
import Freshet.Proof.Core.HopC
import Freshet.Proof.Core.HopD
/-! # The chain of games for consent at binding

The core game is the game with the reductions' unused draws (hop A); that game wins at most as often as the game that draws
a slot's value at binding, plus its bad states (hop B); drawing at binding or at showing, and reading `H` at the first 48
bytes of the value at showing or not, changes nothing (hops C and D); and the game that reads `H` at showing wins at most
as often as the reduction's game against `ShortLived`, plus the end's error and its bad states (hop E). -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem badD_le_one (o₀ : S.Off) (𝒜 : Adversary S) : badD o₀ 𝒜 ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
theorem badB_le_one (o₀ : S.Off) (𝒜 : Adversary S) : badB o₀ 𝒜 ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _
theorem oddsAt_le_one' (p : P Prop) (T : Tb) : oddsAt p T ≤ 1 := mean_le_one _ fun _ => ind_le_one _

/-- **The chain.** The core game with no reused binding wins at most as often as the reduction against one signer of
`ShortLived`, plus the chances of bad states in the two games and the end's error. -/
theorem chance_noReuse_le (o₀ : S.Off) (𝒜 : Adversary S) :
    Pr (gameE S noReuse 𝒜) ≤ ShortLived.chance S (embed o₀ 𝒜) + (badD o₀ 𝒜).toReal + (badB o₀ 𝒜).toReal +
      4 * S.cap / 2 ^ 512 := by
  have ne : ∀ x : ℝ≥0∞, x ≤ 1 → x ≠ ⊤ := fun x h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have ε_ne : ((4 * S.cap : ℝ≥0∞) / 2 ^ 512) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)) (by simp)
  have ε_eq : ((4 * S.cap : ℝ≥0∞) / 2 ^ 512).toReal = (4 * S.cap / 2 ^ 512 : ℝ) := by
    rw [ENNReal.toReal_div]; simp
  unfold ShortLived.chance
  rw [pr_game_eq', pr_eq (game' S noReuse 𝒜)]
  have hB := odds_game'_le o₀ 𝒜
  have hE := odds_B_le o₀ 𝒜
  have hD : Pr (game S o₀ false false false 𝒜) = Pr (game S o₀ true true false 𝒜) := by
    rw [pr_B_eq_C, pr_C_eq_D]
  calc (oddsAt (game' S noReuse 𝒜) fun _ => none).toReal
      ≤ (oddsAt (game S o₀ false false false 𝒜) (fun _ => none) + badD o₀ 𝒜).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne _ (oddsAt_le_one' _ _), ne _ (badD_le_one o₀ 𝒜)⟩) hB
    _ = Pr (game S o₀ false false false 𝒜) + (badD o₀ 𝒜).toReal := by
        rw [ENNReal.toReal_add (ne _ (oddsAt_le_one' _ _)) (ne _ (badD_le_one o₀ 𝒜)), pr_eq]
    _ = (oddsAt (game S o₀ true true false 𝒜) fun _ => none).toReal + (badD o₀ 𝒜).toReal := by rw [hD, pr_eq]
    _ ≤ ((oddsAt (ShortLived.game S (embed o₀ 𝒜)) fun _ => none) + (4 * S.cap : ℝ≥0∞) / 2 ^ 512 + badB o₀ 𝒜).toReal +
          (badD o₀ 𝒜).toReal := by
        gcongr
        exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne _ (oddsAt_le_one' _ _), ε_ne⟩, ne _ (badB_le_one o₀ 𝒜)⟩
    _ = _ := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ne _ (oddsAt_le_one' _ _), ε_ne⟩) (ne _ (badB_le_one o₀ 𝒜)),
          ENNReal.toReal_add (ne _ (oddsAt_le_one' _ _)) ε_ne, ε_eq, ← pr_eq]
        ring
end Freshet.Core.Games
