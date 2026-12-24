import Ml87.Common.Ladder.Statement.Plant
import Ml87.Common.Ladder.Proof.Each
import Ml87.Common.Ladder.Proof.Ring
import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Tools.Mean
import Ml87.Common.Ladder.Statement.Convolve
import Ml87.Common.Ladder.Proof.Verify
import Ml87.Common.Tools.Ring
import Ml87.Common.Tools.Norm
import Ml87.Common.Ladder.Proof.LowPart
import Ml87.Common.Tools.StatDistBind
-- A copy of `Common.Ladder.Proof.PlantGame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Planting one target in all keys: the game -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal BigOperators
variable {W : World} {N : ℕ}

theorem mean_unif_ofReal {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) :
    mean (unif α) (fun a => .ofReal (f a)) = .ofReal (𝔼 a, f a) := by
  rw [mean_unif, expect_eq_sum_div_card, card_univ, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a]
theorem plantGap_nonneg (A : Mat) : 0 ≤ plantGap A := expect_nonneg fun _ _ => statDist_nonneg _ _
theorem plantGap_le_one (A : Mat) : plantGap A ≤ 1 := expect_le univ_nonempty fun _ _ => statDist_le_one _ _
theorem size_wideShift {g : Vec 7 ℤ} (hg : g ∈ wideShift.support) : size g ≤ 4089 :=
  Ladder.size_le_iff.2 fun i => by have := boxInt_range hg i; omega

/-- Uniform keys against planted keys, for one matrix. -/
theorem uniform_le_planted (A : Mat) (φ : (Fin N → Vec 8 Fq) → ℝ≥0∞) (h1 : ∀ k, φ k ≤ 1) :
    mean (each N fun _ => unif (Vec 8 Fq)) φ ≤
      mean (unif (Vec 8 Fq)) (fun t => mean (each N fun _ => wideShift.bind (plantedKey A t)) φ) +
        N * .ofReal (plantGap A) := by
  rw [plantGap, ← mean_unif_ofReal fun _ => statDist_nonneg _ _, ← mean_mul, ← mean_add]
  refine le_mean _ fun t _ => (mean_le_add_excess _ _ h1).trans (add_le_add le_rfl ((excess_each N _ _).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ofReal_statDist, excess_comm]

theorem plantLoss_unif {W : World} (e : W.env.law W.matrix = unif (Rho × Mat)) : World.plantLoss W = 𝔼 A, plantGap A := by
  rw [World.plantLoss, e, ← mean_map (unif (Rho × Mat)) Prod.snd fun A => ENNReal.ofReal (plantGap A), unif_snd,
    mean_unif_ofReal plantGap_nonneg, ENNReal.toReal_ofReal (expect_nonneg fun _ _ => plantGap_nonneg _)]
theorem law_sample' {Q α : Type} {R : Q → Type} (E : Env Q R) (p : PMF α) : E.law (sample p) = p := by
  simp only [Env.law, lawWith_sample, PMF.map_comp]
  exact (congrArg _ (funext fun _ => PMF.map_id p)).trans (PMF.bind_const _ _)
theorem plantedSize_of (h : 𝔼 A, plantGap A ≤ 1 / 2 ^ 190) : PlantedSize := by
  refine ⟨h, (plantLoss_unif (law_sample' _ _)).trans_le h, fun Z V ν => (plantLoss_unif (law_sample' _ _)).trans_le h,
    fun H E => ?_⟩
  have e : (World.plain H E).env.law (World.plain H E).matrix = (unif Rho).map fun rho => (rho, E rho) :=
    ((Same.sample_map (unif Rho) (fun rho => (rho, E rho)) pure).symm.law _).trans
      ((congrArg _ (bind_pure _)).trans (law_sample' _ _))
  rw [World.plantLoss, e, mean_map, mean_unif_ofReal fun _ => plantGap_nonneg _,
    ENNReal.toReal_ofReal (expect_nonneg fun _ _ => plantGap_nonneg _)]
end Common.Ladder
