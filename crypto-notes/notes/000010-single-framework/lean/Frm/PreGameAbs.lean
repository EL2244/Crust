import Frm.CmaAbs
import Frm.PreGame
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb Pp In X Out Sg HX HY A C A' C' α : Type}

section absorb
variable (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) A C)
noncomputable def absStep (t : S.τ) : SH Pt In HX ⊕ A' → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) ((SB Pb HY ⊕ C') × S.τ)
  | .inl h => (inL (call h)).map fun b => (.inl b, t)
  | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)
theorem absorb_eq (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α) : S.absorb T = (T.via (absStep S) S.t0).map Prod.fst := by
  unfold Simu.absorb; congr 2; funext t q; cases q <;> rfl
variable (P : Pol Pt) (vf : Pb → In → Sg → Prog HX HY Bool)
theorem E_last_on (o l) (t : S.τ) (s : I.σ) (g : Bool → Rat) :
    ((endL P vf o l).run (S.on I).sys.step (t, s)).E (fun r => g r.1) = ((endL P vf o l).run I.sys.step s).E fun r => g r.1 := by
  simp only [endL, Prog.run, E_bind, E_map]
  refine E_congr _ fun x => ?_
  rcases x with ⟨y | _ | (_ | k), s'⟩
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · dsimp only
    split
    · simp only [Prog.run, E_pure]
    · exact Ev.E_hash_on S I _ t s' g
theorem E_note_abs (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α) (L : List (Appr Pt In)) (t : S.τ) (s : I.σ)
    (G : α → List (Appr Pt In) → S.τ → I.σ → Rat) :
    (T.run (wrap note (S.on I).sys.step) (L, (t, s))).E (fun r => G r.1 r.2.1 r.2.2.1 r.2.2.2) =
      ((T.via (absStep S) t).run (wrap note I.sys.step) (L, s)).E fun r => G r.1.1 r.2.1 r.1.2 r.2.2 := by
  induction T generalizing L t s with
  | ret x => simp only [via, Prog.run, E_pure]
  | ask q k ih =>
    simp only [via, Prog.run, E_bind, E_run_bind, Ev.E_note]
    cases q with
    | inl h =>
      simp only [absStep, E_run_map, inL, call, Prog.run, E_bind, Ev.E_note, E_map, E_pure]
      exact E_congr _ fun r => by rw [ih]; cases h <;> rfl
    | inr a =>
      simp only [absStep, E_run_map, E_map, wrap, Ev.noted]
      refine Eq.trans ?_ (Ev.E_note_inR I (S.step t a) L s _).symm
      exact E_congr _ fun r => ih _ _ _ _
  | coin d k ih => simp only [via, Prog.run, E_bind, ih]
theorem forge_absorb (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') (Pt × In × Sg)) :
    forge P true vf (S.on I) T = forge P true vf I (S.absorb T) := by
  refine (E_out (game P true vf T) (S.on I).sys fun b => ind b).trans
    (Eq.trans ?_ (E_out (game P true vf (S.absorb T)) I.sys fun b => ind b).symm)
  refine (E_map (fun s => (S.t0, s)) I.init _).trans (E_congr _ fun s => ?_)
  refine (E_run_bind (S.on I).sys.step (T.via note []) (fun r => endL P vf r.1 r.2) (S.t0, s) _).trans
    (Eq.trans ?_ (E_run_bind I.sys.step ((S.absorb T).via note []) (fun r => endL P vf r.1 r.2) s _).symm)
  have a := E_run_via note (S.on I).sys.step T [] (S.t0, s) fun r =>
    ((endL P vf r.1 r.2.1).run (S.on I).sys.step r.2.2).E fun x => ind x.1
  have b := E_run_via note I.sys.step (S.absorb T) [] s fun r => ((endL P vf r.1 r.2.1).run I.sys.step r.2.2).E fun x => ind x.1
  refine a.trans (Eq.trans ?_ b.symm)
  rw [absorb_eq, E_run_map, ← E_note_abs S I T [] S.t0 s fun o L _ s' => ((endL P vf o L).run I.sys.step s').E fun x => ind x.1]
  exact E_congr _ fun r => E_last_on S I P vf _ _ _ _ fun x => ind x
end absorb

/-- **Whatever realizes the scheme with presignatures is unforgeable**, up to its error, if the game with presignatures is hard. -/
theorem pre_bound (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) {δ : Rat} {R : Res (SH Pt In HX) (SB Pb HY) A C}
    {S : Simu A C (QA Pt In HX) (QC Pt Pb Pp In Out HY)} (h : Realizes δ R S (preRes F P uY))
    (vf : Pb → In → Sg → Prog HX HY Bool) (T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × In × Sg)) :
    forge P true vf R T ≤ preEuf F vf uY (toPre (S.absorb T)) + δ := by
  have a : forge P true vf R T ≤ forge P true vf (S.on (preRes F P uY)) T + δ := h _ _ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  rw [forge_absorb] at a
  exact Rat.le_trans a (Rat.add_le_add_right.2 (forge_le_preEuf F P uY vf _))

end Frm.Pre
