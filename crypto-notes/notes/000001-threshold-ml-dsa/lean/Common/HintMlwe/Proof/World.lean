import Common.HintMlwe.Proof.Bridge
import Common.Tools.Law
/-! # The same step for the game of `World.hintMlwe` -/
noncomputable section
namespace Common.HintMlwe
open scoped ENNReal
variable {α : Type} {N : ℕ}

theorem law_sample_true (p : PMF α) (f : α → P Prop) (T) :
    law (sample p >>= f) T True = mean p fun a => law (f a) T True := by
  show (p.bind fun a => law (f a) T) True = _
  simp only [PMF.bind_apply, mean]

theorem real_eq (π1 π2 σ1 σ2 : ℝ) (D : Rho × Mat → Vec 6 Fq × (Fin N → Hint) → P Prop) :
    Pr (do
      let a ← sample (unif (Rho × Mat)); let s ← sample (gauss₂ π1 π2)
      D a (image a.2 s, ← sample (hints N σ1 σ2 s))) =
    Pr (do
      let A ← sample (unif Mat); let y ← sample (hinted N π1 π2 σ1 σ2 True A)
      D (← sample (unif Rho), A) y) := by
  refine congrArg ENNReal.toReal ?_
  simp only [law_sample_true, hinted, mean_unif_prod, if_true, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg (mean _) (funext fun A => ?_)
  rw [mean_comm]
  refine congrArg (mean _) (funext fun s => ?_)
  exact mean_comm ..

theorem ideal_eq (π1 π2 σ1 σ2 : ℝ) (D : Rho × Mat → Vec 6 Fq × (Fin N → Hint) → P Prop) :
    Pr (do
      let a ← sample (unif (Rho × Mat)); let s ← sample (gauss₂ π1 π2)
      D a (← sample (unif _), ← sample (hints N σ1 σ2 s))) =
    Pr (do
      let A ← sample (unif Mat); let y ← sample (hinted N π1 π2 σ1 σ2 False A)
      D (← sample (unif Rho), A) y) := by
  refine congrArg ENNReal.toReal ?_
  simp only [law_sample_true, hinted, mean_unif_prod, if_false, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg (mean _) (funext fun A => ?_)
  rw [mean_comm]
  refine congrArg (mean _) (funext fun s => ?_)
  rw [mean_comm]
  refine congrArg (mean _) (funext fun t => ?_)
  exact mean_comm ..

theorem toWorld (h : HintToRounded) : HintMlweToRounded := by
  intro N π1 π2 σ1 σ2 B x D h0 hx hx' h1 h2 p1 p2 w1 w2 chi
  have key := h N π1 π2 σ1 σ2 B x (withSeed D) h0 hx hx' h1 h2 p1 p2 w1 w2
  have e : World.rom.hintMlwe N (gauss₂ π1 π2) (gauss₂ σ1 σ2) D =
      Pr (do let A ← sample (unif Mat); withSeed D A (← sample (hinted N π1 π2 σ1 σ2 True A))) -
      Pr (do let A ← sample (unif Mat); withSeed D A (← sample (hinted N π1 π2 σ1 σ2 False A))) :=
    congrArg₂ (· - ·) ((World.rom_pr _).trans (real_eq π1 π2 σ1 σ2 D)) ((World.rom_pr _).trans (ideal_eq π1 π2 σ1 σ2 D))
  have c1 : 1 ≤ chi := Real.one_le_exp (by positivity)
  have i1 : Pr (do let A ← sample (unif Mat); withSeed D A (← sample (hinted N π1 π2 σ1 σ2 False A))) ≤ 1 :=
    (World.rom_pr _).symm.trans_le (Env.pr_le_one _ _)
  have c2 : 0 ≤ chi ^ 2 - 1 := by nlinarith
  change _ ≤ _ + chi * _ + chi ^ 2 * _ at key
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left i1 c2]

end Common.HintMlwe
