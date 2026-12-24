import Frm.Cma
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In HX HY K Out A C A' C' α : Type} (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)

theorem forge_mono {δ : Rat} {R R' : Res (SH Pt In HX) (SB Pb HY) A C} (h : Le δ R R') (T) :
    forge P once vf R T ≤ forge P once vf R' T + δ := h _ _ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩

noncomputable def last (r : (Pt × In × Out) × List (Appr Pt In)) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool :=
  .ask (.inl (.key r.1.1)) fun a => match a with
    | .inl (.key (some k)) => if P.Signed once r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
    | _ => .ret false
theorem game_last (T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × In × Out)) :
    game P once vf T = (T.via note []).bind (last P once vf) :=
  congrArg (Prog.bind (T.via note [])) (funext fun r => congrArg (Prog.ask _) (funext fun a => by
    rcases a with (_ | _ | (_ | _)) | _ <;> rfl))

variable (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) A C)
noncomputable def absStep (t : S.τ) : SH Pt In HX ⊕ A' → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) ((SB Pb HY ⊕ C') × S.τ)
  | .inl h => (inL (call h)).map fun b => (.inl b, t)
  | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)
theorem absorb_eq (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α) : S.absorb T = (T.via (absStep S) S.t0).map Prod.fst := by
  unfold Simu.absorb; congr 2; funext t q; cases q <;> rfl

theorem E_hash_on (U : Prog HX HY α) (t : S.τ) (s : I.σ) (g : α → Rat) :
    ((viaHash U).run (S.on I).sys.step (t, s)).E (fun r => g r.1) = ((viaHash U).run I.sys.step s).E fun r => g r.1 := by
  induction U generalizing s with
  | ret x => simp only [viaHash, Prog.run, E_pure]
  | ask x k ih =>
    simp only [viaHash, Prog.run, E_bind, E_map]
    exact E_congr _ fun r => by
      cases r.1 with
      | y y => exact ih y r.2
      | unit => simp only [E_run_fail]
      | key o => simp only [E_run_fail]
  | coin d k ih => simp only [viaHash, Prog.run, E_bind, ih]

theorem E_last_on (r) (t : S.τ) (s : I.σ) (g : Bool → Rat) :
    ((last P once vf r).run (S.on I).sys.step (t, s)).E (fun r => g r.1) =
      ((last P once vf r).run I.sys.step s).E fun r => g r.1 := by
  simp only [last, Prog.run, E_bind, E_map]
  refine E_congr _ fun x => ?_
  rcases x with ⟨y | _ | (_ | k), s'⟩
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · dsimp only
    split
    · simp only [Prog.run, E_pure]
    · exact E_hash_on S I _ t s' g

theorem E_note_inR (U : Prog A C α) (L : List (Appr Pt In)) (s : I.σ) (G) :
    ((inR U : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α).run (wrap note I.sys.step) (L, s)).E G =
      (U.run I.adv s).E fun r => G (r.1, (L, r.2)) := by
  induction U generalizing s with
  | ret x => simp only [inR, Prog.run, E_pure]
  | ask q k ih => simp only [inR, Prog.run, E_bind, E_note, E_map, noted, ih]
  | coin d k ih => simp only [inR, Prog.run, E_bind, ih]

theorem E_note_abs (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α) (L : List (Appr Pt In)) (t : S.τ) (s : I.σ)
    (G : α → List (Appr Pt In) → S.τ → I.σ → Rat) :
    (T.run (wrap note (S.on I).sys.step) (L, (t, s))).E (fun r => G r.1 r.2.1 r.2.2.1 r.2.2.2) =
      ((T.via (absStep S) t).run (wrap note I.sys.step) (L, s)).E fun r => G r.1.1 r.2.1 r.1.2 r.2.2 := by
  induction T generalizing L t s with
  | ret x => simp only [via, Prog.run, E_pure]
  | ask q k ih =>
    simp only [via, Prog.run, E_bind, E_run_bind, E_note]
    cases q with
    | inl h =>
      simp only [absStep, E_run_map, inL, call, Prog.run, E_bind, E_note, E_map, E_pure]
      exact E_congr _ fun r => by rw [ih]; cases h <;> rfl
    | inr a =>
      simp only [absStep, E_run_map, E_map, wrap, noted]
      refine Eq.trans ?_ (E_note_inR I (S.step t a) L s _).symm
      exact E_congr _ fun r => ih _ _ _ _
  | coin d k ih => simp only [via, Prog.run, E_bind, ih]

/-- **A forger against S on I is, with S inside, a forger against I.** -/
theorem forge_absorb (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') (Pt × In × Out)) :
    forge P once vf (S.on I) T = forge P once vf I (S.absorb T) := by
  unfold forge Pr
  rw [E_out, E_out, game_last, game_last, absorb_eq]
  refine (E_map _ _ _).trans (E_congr _ fun s => ?_)
  rw [E_run_bind, E_run_bind]
  have a := E_run_via note (S.on I).sys.step T [] (S.t0, s) fun r =>
    ((last P once vf (r.1, r.2.1)).run (S.on I).sys.step r.2.2).E fun x => ind (id x.1)
  have b := E_run_via note I.sys.step ((T.via (absStep S) S.t0).map Prod.fst) [] s fun r =>
    ((last P once vf (r.1, r.2.1)).run I.sys.step r.2.2).E fun x => ind (id x.1)
  refine a.trans (Eq.trans ?_ b.symm)
  rw [E_run_map, ← E_note_abs S I T [] S.t0 s fun o L _ s' => ((last P once vf (o, L)).run I.sys.step s').E fun x => ind (id x.1)]
  exact E_congr _ fun r => E_last_on P once vf S I _ _ _ fun x => ind (id x)

theorem ar_le {a b c δ : Rat} (h : a ≤ b + δ) (h' : b ≤ c) : a ≤ c + δ := by grind
/-- **Whatever realizes the single-party algorithm is as unforgeable as the single-party scheme.** -/
theorem realizes_cma {δ : Rat} (F : Alg K Pb In Out HX HY) (uY : List HY) {R : Res (SH Pt In HX) (SB Pb HY) A C}
    {σ : Simu A C (FA Pt In HX) (FC Pt Pb In Out HY)} (h : Realizes δ R σ (F.res P once uY)) (T) :
    forge P once vf R T ≤ cma F vf uY (toCma (σ.absorb T)) + δ :=
  ar_le (forge_mono P once vf h T) (forge_absorb P once vf σ _ T ▸ forge_le_cma F P once uY vf _)

end Frm.Ev
