import Frm.AdStillMain
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb In HX HY Out A C A' C' α : Type} {δ : Rat}
section
variable (ok : List Pt → Prop) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)
theorem forgeA_mono {R R' : Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) A C} (h : Le δ R R') (T) :
    forgeA ok once vf R T ≤ forgeA ok once vf R' T + δ := h _ _ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
theorem forgeA_eq (R : Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) A C) (T) : forgeA ok once vf R T =
    R.init.E fun s => (T.run (wrap noteA R.sys.step) (([], []), s)).E fun r =>
      ((finA ok once vf (r.1, r.2.1)).run R.sys.step r.2.2).E fun x => ind (id x.1) :=
  (E_out ((T.via noteA ([], [])).bind (finA ok once vf)) R.sys fun b => ind (id b)).trans
    (E_congr _ fun s => run_game noteA R.sys.step T _ s _ fun b => ind (id b))
variable (S : Simu A' C' A C) (I : Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) A C)
noncomputable def absStep (t : S.τ) : (SH Pt In HX ⊕ Pt) ⊕ A' → GP Pt Pb In HX HY A C (((SB Pb HY ⊕ Unit) ⊕ C') × S.τ)
  | .inl h => (inL (call h)).map fun b => (.inl b, t)
  | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)
theorem absorb_eq (T : GP Pt Pb In HX HY A' C' α) : S.absorb T = (T.via (absStep S) S.t0).map Prod.fst := by
  unfold Simu.absorb; congr 2; funext t q; cases q <;> rfl
theorem E_hash_on (U : Prog HX HY α) (t : S.τ) (s : I.σ) (g : α → Rat) :
    ((hashA U).run (S.on I).sys.step (t, s)).E (fun r => g r.1) = ((hashA U).run I.sys.step s).E fun r => g r.1 := by
  induction U generalizing s with
  | ret x => simp only [hashA, Prog.run, E_pure]
  | ask x k ih =>
    simp only [hashA, Prog.run, E_bind, E_map]
    exact E_congr _ fun r => by
      rcases r with ⟨(y | _ | _) | _, s'⟩
      · exact ih y s'
      all_goals simp only [E_run_fail]
  | coin d k ih => simp only [hashA, Prog.run, E_bind, ih]
theorem E_fin_on (r) (t : S.τ) (s : I.σ) (g : Bool → Rat) :
    ((finA ok once vf r).run (S.on I).sys.step (t, s)).E (fun r => g r.1) = ((finA ok once vf r).run I.sys.step s).E fun r => g r.1 := by
  simp only [finA, Prog.run, E_bind, E_map]
  refine E_congr _ fun x => ?_
  rcases x with ⟨(y | _ | (_ | k)) | _, s'⟩
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · simp only [Prog.run, E_pure]
  · dsimp only
    split
    · simp only [Prog.run, E_pure]
    · exact E_hash_on S I _ t s' g
  · simp only [Prog.run, E_pure]
theorem E_noteA {σ : Type} (st : Step σ ((SH Pt In HX ⊕ Pt) ⊕ A) ((SB Pb HY ⊕ Unit) ⊕ C)) (l s q G) :
    (wrap noteA st (l, s) q).E G = (st s q).E fun r => G (r.1, (nxt l q, r.2)) := by
  rw [E_wrap]; simp only [noteA, E_ask, E_ret]
theorem E_note_inR (U : Prog A C α) (l) (s : I.σ) (G) :
    ((inR U : GP Pt Pb In HX HY A C α).run (wrap noteA I.sys.step) (l, s)).E G = (U.run I.adv s).E fun r => G (r.1, (l, r.2)) := by
  induction U generalizing s with
  | ret x => simp only [inR, Prog.run, E_pure]
  | ask q k ih => simp only [inR, Prog.run, E_bind, E_noteA, E_map, nxt, ih]
  | coin d k ih => simp only [inR, Prog.run, E_bind, ih]
theorem E_note_abs (T : GP Pt Pb In HX HY A' C' α) (l) (t : S.τ) (s : I.σ) (G : α → (AL Pt In × List Pt) → I.σ → Rat) :
    (T.run (wrap noteA (S.on I).sys.step) (l, (t, s))).E (fun r => G r.1 r.2.1 r.2.2.2) =
      ((T.via (absStep S) t).run (wrap noteA I.sys.step) (l, s)).E fun r => G r.1.1 r.2.1 r.2.2 := by
  induction T generalizing l t s with
  | ret x => simp only [via, Prog.run, E_pure]
  | ask q k ih =>
    simp only [via, Prog.run, E_bind, E_run_bind, E_noteA]
    cases q with
    | inl h =>
      simp only [absStep, E_run_map, inL, call, Prog.run, E_bind, E_noteA, E_map, E_pure]
      exact E_congr _ fun r => by rw [ih]; rcases h with (_ | _ | _) | _ <;> rfl
    | inr a =>
      simp only [absStep, E_run_map, E_map, wrap, nxt]
      refine Eq.trans ?_ (E_note_inR I (S.step t a) l s _).symm
      exact E_congr _ fun r => ih _ _ _ _
  | coin d k ih => simp only [via, Prog.run, E_bind, ih]
theorem forgeA_absorb (T : GP Pt Pb In HX HY A' C' (Pt × In × Out)) :
    forgeA ok once vf (S.on I) T = forgeA ok once vf I (S.absorb T) := by
  rw [forgeA_eq, forgeA_eq, absorb_eq]
  refine (E_map _ _ _).trans (E_congr _ fun s => ?_)
  rw [E_run_map, ← E_note_abs S I T _ S.t0 s fun o l s' => ((finA ok once vf (o, l)).run I.sys.step s').E fun x => ind (id x.1)]
  exact E_congr _ fun r => E_fin_on ok once vf S I _ _ _ fun x => ind (id x)
end

theorem ar3 {a b c d δ ε : Rat} (h : a ≤ b + δ) (h' : b ≤ c) (h'' : c ≤ d + ε) : a ≤ d + (δ + ε) := by grind

end Frm.Ad
