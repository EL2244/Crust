import RimeCapped.Levers.Proof.Front.Mid
import RimeCapped.Levers.Proof.Front.Search
/-! # Games 1, 3 and 5 from their two parts -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Mid
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) {α : Type}

variable (i : Fin ρ.T) (w : Win) (𝒜 : Adversary D)
theorem chance_eq : chance D i w 𝒜 = (mean (unif (Rho × Mat)) fun a =>
    mean (D.search 64) (·.elim 0 fun r => realWin D i a r.1 w (𝒜 (a, r.2)))).toReal := by
  rw [chance, Pr, law_eq_lazy, lazy_aside (fun _ => unif Out) _ (oracle D) (fun _ => rfl) (by rintro (_ | _) <;> rfl), ← mean_ind_true, mean_map, play,
    mean_lawWith_sample_seq]
  refine congrArg _ (mean_congr _ fun a _ => ?_)
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun r _ => ?_
  rcases r with _ | ⟨x, checks⟩
  · exact (mean_pure _ _).trans ind_false
  · rfl
theorem le_core : (mean (unif (Rho × Mat)) fun a => mean D.laws.piece fun x => mean D.samples fun s => ind (ρ.check x s) *
    mean (D.search 64) (·.elim 0 fun r => coreWin D i a x w (𝒜 (a, r.2.dropLast ++ [s])))) ≤
      .ofReal (Core.chance D D.laws w (front D i 𝒜)) := by
  rw [Core.chance, Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [law_sample, law_and]
  refine mean_mono _ fun a _ => mean_mono _ fun x _ => mean_mono _ fun s _ => mul_le_mul_right ?_ _
  refine le_trans (mean_mono _ fun r _ => ?_) (law_sample (D.search 64) (fun o => Core.run D.laws w a x
    (o.elim (pure ([], ⟨[], 0, fun _ => false⟩)) fun r => Prod.fst <$> (𝒜 (a, r.2.dropLast ++ [s])).serve (Front.answer D i a)
      ⟨fun _ => none, none, none, []⟩)) _).ge
  cases r
  · exact zero_le
  · exact le_rfl

theorem frontStep_of (h : Hide) (l : Link) : FrontStep := by
  intro ρ h1 h2 h3 h4 h5 D i w 𝒜 q n c Qh
  have hε : 0 ≤ onceTerm Qh n + guessTerm ρ Qh n := by unfold onceTerm guessTerm; positivity
  set ε := onceTerm Qh n + guessTerm ρ Qh n
  set X := mean (unif (Rho × Mat)) fun a => mean (D.search 64) (·.elim 0 fun r => coreWin D i a r.1 w (𝒜 (a, r.2))) with hX
  have X1 : X ≠ ⊤ := mean_ne_top _ fun a => mean_le_one _ fun r => by
    cases r
    · exact zero_le
    · exact PMF.coe_le_one _ _
  have step : chance D i w 𝒜 ≤ X.toReal + ε := by
    rw [chance_eq]
    refine toReal_le_add_ofReal X1 hε ?_
    rw [hX, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun r _ => ?_
    cases r
    · exact zero_le
    · exact (h ρ D i a _ w _ q n (c _).1 (c _).2).trans (add_le_add_left (l ρ h1 h2 h3 h4 h5 D i a _ w _) _)
  have hc : 0 ≤ Core.chance D D.laws w (front D i 𝒜) := ENNReal.toReal_nonneg
  refine step.trans ((add_comm _ _).le.trans (add_le_add_right ?_ _))
  by_cases z : D.rate = 0
  · have : X = 0 := (mean_congr _ fun a _ => D.search_zero z 64 fun x cs => coreWin D i a x w (𝒜 (a, cs))).trans (mean_const _ _)
    rw [this, ENNReal.toReal_zero]
    exact div_nonneg hc ENNReal.toReal_nonneg
  have r1 : D.rate ≠ ⊤ := mean_ind_ne_top _ _
  rw [D.passRate_eq, le_div_iff₀ (ENNReal.toReal_pos z r1), mul_comm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_le_of_le_ofReal hc (le_trans ?_ (le_core D i w 𝒜))
  rw [hX, ← mean_mul]
  exact mean_mono _ fun a _ => D.search_le 64 fun x cs => coreWin D i a x w (𝒜 (a, cs))
end RimeCapped.Levers
