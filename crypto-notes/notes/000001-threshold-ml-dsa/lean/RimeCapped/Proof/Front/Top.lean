import RimeCapped.Proof.Front.Mid
import RimeCapped.Proof.Front.Search
/-! # Games 1, 3 and 5 from their two parts -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Mid
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) {α : Type}

theorem lazy_eq_ro {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ν p T
/-- Random oracles beside random oracles are random oracles on one table. -/
theorem lazy_aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
    (μ : (z : Z ⊕ Z') → PMF (Two V V' z)) (h : ∀ z, μ (.inl z) = ν z) (h' : ∀ z, μ (.inr z) = ν' z) (d : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' d) (fun _ => none) = (lawWith (ro μ) d fun _ => none).map Prod.fst := by
  let abs (u : Tab V' × Tab V) : Tab (Two V V') := fun | .inl z => u.2 z | .inr z => u.1 z
  have e0 : abs (fun _ => none, fun _ => none) = fun _ => none := funext fun | .inl _ => rfl | .inr _ => rfl
  have e1 (T' T z v) : abs (T', update T z v) = update (abs (T', T)) (.inl z) v := funext fun
    | .inl y => by
      by_cases c : y = z
      · subst c; simp [abs]
      · rw [update_of_ne (mt Sum.inl.inj c)]; exact update_of_ne c _ _
    | .inr y => (update_of_ne Sum.inr_ne_inl _ _).symm
  have e2 (T' T z v) : abs (update T' z v, T) = update (abs (T', T)) (.inr z) v := funext fun
    | .inr y => by
      by_cases c : y = z
      · subst c; simp [abs]
      · rw [update_of_ne (mt Sum.inr.inj c)]; exact update_of_ne c _ _
    | .inl y => (update_of_ne Sum.inl_ne_inr _ _).symm
  rw [← e0, ← lawWith_abs (h := under (ro ν) (keeps ν')) abs, lazy_eq_ro, aside, lawWith_map, lawWith_serve]
  · simp only [PMF.map_comp]; rfl
  rintro (z | z) ⟨T', T⟩
  · rw [under, keeps, lawWith_map, lawWith_call]
    rcases c : T z with _ | v
    · rw [ro_none ν c, ro_none μ (z := .inl z) c, h]
      simp only [PMF.map_comp, comp_def, e1]; congr!
    · rw [ro_some ν c, ro_some μ (z := .inl z) c]
      simp only [PMF.pure_map]
  · rcases c : T' z with _ | v
    · rw [ro_none μ (z := .inr z) c, h']
      simp only [under, keeps, c, lawWith_map, lawWith_sample, PMF.map_comp, comp_def, e2]; congr!
    · rw [ro_some μ (z := .inr z) c]
      simp only [under, keeps, c, lawWith_pure, PMF.pure_map]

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
theorem law_and (c : Prop) (p : P Prop) (T) : law (p >>= fun r => pure (c ∧ r)) T True = ind c * law p T True := by
  simp only [law_eq_lazy, lazy_eq_ro, ← mean_ind_true, mean_map, mean_lawWith_seq, mean_lawWith_pure, ind_and, mean_mul]
theorem law_sample (l : PMF α) (f : α → P Prop) (T) : law (sample l >>= f) T True = mean l fun a => law (f a) T True :=
  bind_apply' l _ _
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
end RimeCapped
