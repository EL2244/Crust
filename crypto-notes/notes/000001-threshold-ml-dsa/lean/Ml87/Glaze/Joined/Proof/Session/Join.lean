import Ml87.Glaze.Joined.Proof.Session.Plan
-- A copy of `Glaze.Joined.Proof.Session.Join` at the constants of ML-DSA-87.
/-! # Sessions: the steps give the claim -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

theorem mean_mixed (U : PieceSet Γ.ρ) (φ : Keys Γ → ℝ≥0∞) : mean (Common.unif (Keys Γ)) φ =
    mean (Common.unif (Keys Γ)) fun K => mean (Common.unif (Keys Γ)) fun K' => φ (mixed U K K') := by
  let e : Keys Γ × Keys Γ ≃ Keys Γ × Keys Γ := Function.Involutive.toPerm (fun x => (mixed U x.1 x.2, mixed U x.2 x.1)) fun x => by
    ext i l <;> simp only [mixed] <;> split_ifs <;> rfl
  have h (ψ : Keys Γ × Keys Γ → ℝ≥0∞) : mean (Common.unif (Keys Γ × Keys Γ)) ψ =
      mean (Common.unif (Keys Γ)) fun K => mean (Common.unif (Keys Γ)) fun K' => ψ (K, K') := by
    rw [unif_prod, mean_bind]; simp only [mean_map]
  have := h fun x => φ (e x).1
  rw [← mean_map (f := e) (g := fun x => φ x.1), unif_map_equiv, h] at this
  simp only [mean_const] at this
  exact this

theorem sessions_of (split : Split) (lift : Lift) (coll : Collides) (off : Offs) (cheap : Counting) (middle : Middle)
    (late : Late) (hidden : Hidden) (plain : Plain) : Reduced := by
  intro Γ n C U j A fit sub cnt B T δ
  have ch := cheap Γ n C U j A fit sub cnt
  have w : cleanWin n U B ≤ Pr (forging n U B j) + 0 := (lift Γ n U B fit j _ 0 le_rfl).1 fun g => by
    rw [← (plain Γ n U B fit g j).1, ENNReal.ofReal_zero, add_zero]
    refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
    rw [mean_mixed U]
    refine mean_mono _ fun K _ => mean_le _ fun K' _ => (middle Γ n U B fit g j d a K K').1.trans ?_
    exact (late Γ n U B fit g j d a K fun r c => ind (CoreWin U g (keyOf d a).pub r.1 c)).le
  have f (l) : stopped n U B (.fail l) ≤ Pr (failing n U B l) + 0 := (lift Γ n U B fit l _ 0 le_rfl).2 _ fun g => by
    rw [← (plain Γ n U B fit g l).2, ENNReal.ofReal_zero, add_zero]
    refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
    rw [mean_mixed U]
    refine mean_mono _ fun K _ => mean_le _ fun K' _ => (middle Γ n U B fit g l d a K K').2.1.trans ?_
    exact (late Γ n U B fit g l d a K fun _ c => ind (Failed c)).le
  have h : stopped n U B .hit ≤ Pr (pure False) + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 :=
    (lift Γ n U B fit j _ _ (by positivity)).2 _ fun g => by
      refine le_trans (mean_le _ fun a _ => mean_le _ fun d _ => ?_) le_add_self
      rw [mean_mixed U]
      exact mean_le _ fun K _ => (mean_mono _ fun K' _ => (middle Γ n U B fit g j d a K K').2.2).trans (hidden Γ n U B fit ch g j d a K)
  have z : Pr (pure False) = 0 := by
    show ((PMF.pure False : PMF Prop) True).toReal = 0
    simp
  have s := split Γ n U B fit
  have c := coll Γ n U B fit ch
  have o := off Γ n U B fit
  have sum := sum_le_sum fun l (_ : l ∈ U.1ᶜ) => f l
  simp only [add_zero] at sum w
  rw [z] at h
  change _ ≤ _ + _ + _ + Pr (forging n U B j) + ∑ l ∈ U.1ᶜ, Pr (failing n U B l)
  linarith

end Glaze.Game.Joined.Sess
