import Model.PE.Defs
namespace E2E.PE
open MM Skel Skel.Dist Classical
attribute [local irreducible] Par.step Par.moved Par.outAt Par.fresh secOf FitS unifT
variable {R : Par} {Φ α : Type} {nw : Nw Φ}

theorem lazy_after (T : Skel.Prog RunIn RunOut α) (G : α → Rat) (ω : Om) (φ : Φ) (t : RunSt) (y : Fix) :
    (T.run (ideal R nw).stepD ((ω, φ), (t, some y))).E (fun r => G r.1)
      = (T.run (engKB R).step (ω, t, some y)).E fun r => G r.1 := by
  induction T generalizing t with
  | ret x => simp only [Prog.run, E_pure]
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b t
  | ask q k ih =>
    simp only [Prog.run, E_bind, engKB, PMach.stepD, ideal, Par.stepKB, E_map] at ih ⊢
    generalize R.step ω t q = r
    obtain ⟨o, u⟩ := r
    cases o with
    | pass o cs f =>
      by_cases c : cs.take (R.k + 6) = y.cs
      · simp only [c, if_true, E_pure]; exact ih _ _
      · simp only [c, if_false, E_zero_dist]
    | _ => simp only [E_pure]; exact ih _ _

theorem lazy_before [FinT Φ] [Nonempty Φ] (law : ∀ ω t c a, Eqv ((unifT Φ).map (nw ω t c a)) (R.fresh ω t c a))
    (T : Skel.Prog RunIn RunOut α) (G : α → Rat) (ω : Om) (t : RunSt) :
    (unifT Φ).E (fun φ => (T.run (ideal R nw).stepD ((ω, φ), (t, none))).E fun r => G r.1)
      = (T.run (engKB R).step (ω, t, none)).E fun r => G r.1 := by
  induction T generalizing t with
  | ret x => simp only [Prog.run, E_pure]; rw [E_const, unifT_mass, Rat.one_mul]
  | coin d k ih => simp only [Prog.run, E_bind]; rw [E_comm]; exact E_congr _ fun b => ih b t
  | ask q k ih =>
    have aft := fun a φ u y => lazy_after (R := R) (nw := nw) (k a) G ω φ u y
    simp only [Prog.run, E_bind, engKB, PMach.stepD, ideal, Par.stepKB, E_map] at ih aft ⊢
    generalize R.step ω t q = r
    obtain ⟨o, u⟩ := r
    cases o with
    | pass o cs f =>
      dsimp only
      by_cases c : FitS R.f (R.hon R.S) (R.outAt ω u (cs.take (R.k + 6))) (secOf (R.hon R.S) (R.outAt ω u (cs.take (R.k + 6))))
      · simp only [c, if_true, E_pure, E_map, aft]
        rw [← law, E_map]
      · simp only [c, if_false, E_zero_dist, E_zero]
    | _ => simp only [E_pure]; exact ih _ _

theorem lazy_ideal (R : Par) : StLazy R := by
  intro Φ _ _ nw law α T g _
  rw [Rat.one_mul]
  refine le_of_eq' ?_
  have e1 : (T.out (ideal R nw).sys).E g = (unifT (Om × Φ)).E fun w =>
      (T.run (ideal R nw).stepD (w, (.init, none))).E fun r => g r.1 := by
    simp only [Prog.out, PMach.sys, E_map, E_bind]; rfl
  have e2 : (T.out (engKB R)).E g = (unifT Om).E fun ω => (T.run (engKB R).step (ω, .init, none)).E fun r => g r.1 := by
    simp only [Prog.out, E_map, E_bind]
    exact E_map (fun ω : Om => ((ω, RunSt.init, none) : Om × RunSt × Option Fix)) (unifT Om) _
  rw [e1, e2, unifT_prod]
  exact E_congr _ fun ω => lazy_before law T g ω .init

end E2E.PE
