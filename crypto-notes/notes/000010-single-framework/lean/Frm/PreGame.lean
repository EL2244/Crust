import Frm.PreGameStep
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb Pp In X Out Sg HX HY : Type}
variable (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) (vf : Pb → In → Sg → Prog HX HY Bool)

noncomputable def endL {A C : Type} (o : Pt × In × Sg) (l : List (Appr Pt In)) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool :=
  .ask (.inl (.key o.1)) fun a => match a with
    | .inl (.key (some k)) => if P.Signed true l o.2.1 then .ret false else viaHash (vf k o.2.1 o.2.2)
    | _ => .ret false
noncomputable def lastL (r : (Pt × In × Sg) × (List (Appr Pt In) × GSt Pt Pp In X HX HY)) : Rat :=
  ((endL P vf r.1 r.2.1).run (sS F P uY) r.2.2).E fun z => ind z.1
noncomputable def lastR (k : X) (r : (In × Sg) × (OS Pp In X × Table HX HY)) : Rat :=
  ((if r.1.1 ∈ r.2.1.2.2 then Prog.ret false else vf (F.pub k) r.1.1 r.1.2).run (lazy uY) r.2.2).E fun z => ind z.1

theorem forge_eq (T) : forge P true vf (preRes F P uY) T =
    F.gen.E fun k => (T.run (wrap note (sS F P uY)) ([], { k := k })).E (lastL F P uY vf) := by
  refine (E_out (game P true vf T) (preRes F P uY).sys fun b => ind b).trans ?_
  refine (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _).trans (E_congr _ fun k => ?_)
  exact (E_run_bind (sS F P uY) (T.via note []) (fun r => endL P vf r.1 r.2) { k := k } _).trans
    (E_run_via note (sS F P uY) T [] { k := k } (lastL F P uY vf))

theorem preEuf_eq (B : Pb → Prog (GQ In HX) (GA Pp Out HY) (In × Sg)) : preEuf F vf uY B =
    F.gen.E fun k => ((B (F.pub k)).run (lo F uY k) ((fun _ => none, [], []), [])).E (lastR F uY vf k) := by
  refine E_congr _ fun k => ?_
  refine (E_out (((B (F.pub k)).via (oracles F k) (fun _ => none, [], [])).bind fun r =>
    if r.1.1 ∈ r.2.2.2 then .ret false else vf (F.pub k) r.1.1 r.1.2)
    ⟨Table HX HY, .pure [], lazy uY⟩ fun b => ind b).trans ((E_pure ([] : Table HX HY) _).trans ?_)
  exact (E_run_bind (lazy uY) ((B (F.pub k)).via (oracles F k) (fun _ => none, [], [])) _ [] _).trans
    (E_run_via (oracles F k) (lazy uY) (B (F.pub k)) (fun _ => none, [], []) [] (lastR F uY vf k))

theorem last_le (k : X) (o : Pt × In × Sg) (t t') (h : Link P k t t') : lastL F P uY vf (o, t) ≤ lastR F uY vf k (o.2, t'.2) := by
  obtain ⟨l0, k', τ, ap, gv0, sl0, us0⟩ := t
  obtain ⟨⟨l, gv⟩, ⟨sl, us, sg⟩, τ'⟩ := t'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7
  have nn : 0 ≤ lastR F uY vf k' (o.2, ((sl0, us0, sg), τ)) := E_nonneg _ fun _ => ind_nonneg _
  unfold lastL endL
  rw [E_ask, s_key]
  by_cases c1 : o.1 ∈ gv0
  · rw [if_pos c1]
    dsimp only
    by_cases c2 : P.Signed true ap o.2.1
    · rw [if_pos c2, E_ret]; exact nn
    · rw [if_neg c2]
      unfold lastR
      dsimp only
      rw [if_neg fun e => c2 (h8 _ e)]
      exact le_of_eq' (E_viaHash F P uY _ _ fun b => ind b)
  · rw [if_neg c1]; dsimp only; rw [E_ret]; exact nn

/-- **No loss from the scheme with approvals to the game with presignatures.** -/
theorem forge_le_preEuf (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) (Pt × In × Sg)) :
    forge P true vf (preRes F P uY) T ≤ preEuf F vf uY (toPre T) := by
  rw [forge_eq, preEuf_eq]
  refine E_mono _ fun k => ?_
  unfold toPre
  rw [E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (toImpl (F.pub k)) (lo F uY k) T ([], []) ((fun _ => none, [], []), [])
    fun r => lastR F uY vf k (r.1.2, r.2.2)).symm)
  exact run_sim (Link P k) (fun s s' q h f f' => link_step F P uY k s s' q h f f') T _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => (by cases h)⟩ _ _ (fun o t t' h => last_le F P uY vf k o t t' h)
    fun r => E_nonneg _ fun _ => ind_nonneg _

end Frm.Pre
