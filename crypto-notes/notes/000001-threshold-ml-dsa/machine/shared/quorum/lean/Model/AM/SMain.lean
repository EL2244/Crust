import Model.AM.SReplay
import Model.AM.SSpare
set_option synthInstance.maxSize 512
namespace E2E.AD
open MM Fields Skel Skel.Dist Classical
open E2E.PE (PMach unifT_prod unifT_mass IsPass)
attribute [local irreducible] Par.step Par.outAt Par.fresh secOf FitS unifT corruptionS kept fixS
variable {X : Explain} {R₀ : Par} {Φ α : Type} {nw : NwS Φ}

noncomputable def stS (X : Explain) : Step SS RQ EA := fun s q => (engSAt X s.1).step s q
theorem stS_corruption (s : SS) (i : Id) : stS X s (.inr i) = if Corruptible s.1 i then .pure (.opened (slice s.1.C i (corruptionS X s i).1),
    (corruptionS X s i).2) else .zero := rfl
theorem stS_act (s : SS) (x : RunIn) : stS X s (.inl x) = (drawS s x).bind fun y =>
    match actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2 with | some r => .pure (.out r.1, r.2) | none => .zero := rfl
theorem corruption_shape (R v t fx i) : ∃ v' t', (corruptionS X (R, v, t, fx) i).2 = (R.addC i, v', t', fx.map fun y => (y.1.corruption R i, y.2)) := by
  unfold corruptionS; cases fx <;> exact ⟨_, _, rfl⟩
theorem lazy_after (T : Skel.Prog RQ EA α) (G : α → Rat) (w) (R v t x) :
    (T.run (idealM X R₀ nw).stepD (w, some (R, v, t, some x))).E (fun r => G r.1) = (T.run (stS X) (R, v, t, some x)).E fun r => G r.1 := by
  induction T generalizing R v t x with
  | ret x => simp only [Prog.run, E_pure]
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b _ _ _ _
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    cases q with
    | inr i =>
      obtain ⟨v', t', e⟩ := corruption_shape (X := X) R v t (some x) i
      rw [stS_corruption, PMach.stepD]
      by_cases f : Corruptible R i
      · simp only [ideal_corruption w (s := (R, v, t, some x)) f, if_pos f, E_pure, e]; exact ih _ _ _ _ _
      · simp only [idealM, Option.getD_some, if_neg f, E_zero_dist]
    | inl y =>
      rw [stS_act, PMach.stepD]
      generalize hI : (idealM X R₀ nw).stepD = I at ih
      simp only [idealM, Option.getD_some, actS, drawS]
      generalize R.step v t y = r
      obtain ⟨o, u⟩ := r
      cases o with
      | pass o cs f =>
        by_cases c : (Joined R u ∧ Par.actor y ∈ R.hon R.S) ∧ cs.take (R.k + 6) = x.1.cs
        · simp only [if_pos c, E_pure, E_bind, Option.map_some]; exact ih _ _ _ _ _
        · simp only [if_neg c, E_zero_dist, E_bind, E_pure, Option.map_none]
      | _ => simp only [E_pure, E_bind, Option.map_some]; exact ih _ _ _ _ _
theorem lazy_before [FinT Φ] [Nonempty Φ]
    (law : ∀ C v t c a, Eqv ((unifT (Φ × (Ix → FP))).map (nw C v t c a)) ((withC R₀ C).fresh v t c a))
    (T : Skel.Prog RQ EA α) (G : α → Rat) (ω : Om) (C v t) :
    (unifT (Φ × (Ix → FP))).E (fun φ => (unifT Raw).E fun u =>
      (T.run (idealM X R₀ nw).stepD (((ω, φ), u), some (withC R₀ C, v, t, none))).E fun r => G r.1)
      = (T.run (stS X) (withC R₀ C, v, t, none)).E fun r => G r.1 := by
  induction T generalizing C v t with
  | ret x => simp only [Prog.run, E_pure, E_const, unifT_mass, Rat.one_mul]
  | coin d k ih =>
    simp only [Prog.run, E_bind]
    rw [E_congr _ fun _ => E_comm _ _ _, E_comm]; exact E_congr _ fun b => ih b _ _ _
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    cases q with
    | inr i =>
      obtain ⟨v', t', e⟩ := corruption_shape (X := X) (withC R₀ C) v t none i
      rw [stS_corruption]
      by_cases f : Corruptible (withC R₀ C) i
      · have : ∀ w, (idealM X R₀ nw).stepD (w, some (withC R₀ C, v, t, none)) (.inr i) = .pure (_, w, _) := fun w => by
          rw [PMach.stepD, ideal_corruption w (s := (withC R₀ C, v, t, none)) f]
        simp only [this, if_pos f, E_pure, e]; exact ih _ (upd C i true) _ _
      · have : ∀ w, (idealM X R₀ nw).stepD (w, some (withC R₀ C, v, t, none)) (.inr i) = .zero := fun w => by
          simp only [PMach.stepD, idealM, Option.getD_some, if_neg f]
        simp only [this, if_neg f, E_zero_dist, E_zero]
    | inl y =>
      have aft := fun a w u x => lazy_after (X := X) (R₀ := R₀) (nw := nw) (k a) G w (withC R₀ C) v u x
      have : ∀ w, (idealM X R₀ nw).stepD (w, some (withC R₀ C, v, t, none)) (.inl y) =
          match actS (withC R₀ C, v, t, none) y fun t c0 a => fixS (withC R₀ C) c0 a (nw C v t c0 a w.1.2) w.2 with
          | some r => .pure (.out r.1, w, some r.2) | none => .zero := fun w => by
        simp only [PMach.stepD, idealM, Option.getD_some, wc_C]
        cases actS (withC R₀ C, v, t, none) y fun t c0 a => fixS (withC R₀ C) c0 a (nw C v t c0 a w.1.2) w.2 <;> rfl
      have lw := law C v
      replace ih := fun a => ih a C v
      simp only [this, stS_act]
      generalize (idealM X R₀ nw).stepD = I at ih aft
      generalize withC R₀ C = R at *
      simp only [actS, drawS]
      generalize R.step v t y = r
      obtain ⟨o, u⟩ := r
      cases o with
      | pass o cs f =>
        dsimp only
        by_cases c : (Joined R u ∧ Par.actor y ∈ R.hon R.S) ∧
          FitS R.f (R.hon R.S) (R.outAt v u (cs.take (R.k + 6))) (secOf (R.hon R.S) (R.outAt v u (cs.take (R.k + 6))))
        · simp only [if_pos c, E_pure, E_map, E_bind, aft]
          rw [← lw, E_map]
        · simp only [if_neg c, E_zero_dist, E_zero, E_bind]
      | _ => simp only [E_pure, E_bind]; exact ih _ _
theorem run_none (T : Skel.Prog RQ EA α) (G : α → Rat) (w) : (T.run (idealM X R₀ nw).stepD (w, none)).E (fun r => G r.1) =
    (T.run (idealM X R₀ nw).stepD (w, some (R₀, w.1.1, .init, none))).E fun r => G r.1 := by
  induction T with
  | ret x => simp only [Prog.run, E_pure]
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ ih
  | ask q k _ => rfl
theorem hopLazy : StLazyS := by
  intro X R Φ _ _ nw law α T g _
  rw [Rat.one_mul]
  refine le_of_eq' ?_
  have e1 : (T.out (idealM X R nw).sys).E g = (unifT ((Om × Φ × (Ix → FP)) × Raw)).E fun w =>
      (T.run (idealM X R nw).stepD (w, none)).E fun r => g r.1 := by
    simp only [Prog.out, PMach.sys, E_map, E_bind]; rfl
  have e2 : (T.out (engSAt X R)).E g = (unifT Om).E fun ω => (T.run (stS X) (R, ω, .init, none)).E fun r => g r.1 := by
    simp only [Prog.out, E_map, E_bind]
    exact E_map (fun ω : Om => ((R, ω, RunSt.init, none) : SS)) (unifT Om) _
  rw [e1, e2, unifT_prod, unifT_prod]
  exact E_congr _ fun ω => by simp only [run_none]; exact lazy_before law T g ω R.C ω .init

/-- **E2 for a key generation or batch.** -/
theorem hopE2KB (R : Par) (h : R.Ok) (k : R.kind ≠ .reshare) :
    SysDom 1 (realM R).sys (engSAt moves R) := fun α T g hg => by
  by_cases kg : R.kind = .keygen
  · have a := hopReplay moves spec quietX R h k _ (nwSK R) (spare_of k (fun _ => moveK kg) (readsK kg) (ltK kg)) (readsK kg) α T g hg
    rw [Rat.one_mul] at a
    refine Rat.le_trans a (hopLazy _ R _ (nwSK R) (fun C v t c a G => ?_) α T g hg)
    have := PE.lawK fun d => G (newK a (Par.wide ((withC R C).viewAt v t (withC R C).i0)) d,
      leadK a (Par.wide ((withC R C).viewAt v t (withC R C).i0)) d, fun _ => 0)
    unfold Par.fresh; rw [if_pos (show (withC R C).kind = _ from kg)]
    simp only [E_map, unifT_prod, nwSK, E_const, unifT_mass, Rat.one_mul] at this ⊢; exact this
  · have b : R.kind = .batch := by cases e : R.kind <;> simp_all
    have a := hopReplay moves spec quietX R h k _ (nwSB R) (spare_of k (fun _ => moveB b) (readsB b) (ltB b)) (readsB b) α T g hg
    rw [Rat.one_mul] at a
    exact Rat.le_trans a (hopLazy _ R _ (nwSB R) (fun C v t c a => by
      have := PP.law_nwB (R := withC R C) (PP.lawB _ _ h.f_pos h.f_le) b v t c a
      exact this) α T g hg)

end E2E.AD
