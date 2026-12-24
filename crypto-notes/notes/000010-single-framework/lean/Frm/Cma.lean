import Frm.CmaStep
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In HX HY K Out : Type}
variable (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (vf : Pb → In → Out → Prog HX HY Bool)

noncomputable def endL (o : Pt × In × Out) (l : List (Appr Pt In)) : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) Bool :=
  .ask (.inl (.key o.1)) fun a => match a with
    | .inl (.key (some k)) => if P.Signed once l o.2.1 then .ret false else viaHash (vf k o.2.1 o.2.2)
    | _ => .ret false
noncomputable def lastL (r : (Pt × In × Out) × (List (Appr Pt In) × FS K Pt In HX HY)) : Rat :=
  ((endL P once vf r.1 r.2.1).run (sS F P once uY) r.2.2).E fun z => ind z.1
noncomputable def lastR (k : K) (r : (In × Out) × (List In × Table HX HY)) : Rat :=
  ((if r.1.1 ∈ r.2.1 then Prog.ret false else vf (F.pub k) r.1.1 r.1.2).run (lazy uY) r.2.2).E fun z => ind z.1

theorem game_eq (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)) :
    game P once vf T = (T.via note []).bind fun r => endL P once vf r.1 r.2 :=
  congrArg (Prog.bind (T.via note [])) (funext fun r => congrArg (Prog.ask _) (funext fun a => by
    rcases a with (_ | _ | (_ | _)) | _ <;> rfl))
theorem forge_eq (T) : forge P once vf (F.res P once uY) T =
    F.gen.E fun k => (T.run (wrap note (sS F P once uY)) ([], (k, [], [], []))).E (lastL F P once uY vf) := by
  refine (E_out (game P once vf T) (F.res P once uY).sys fun b => ind b).trans ?_
  rw [game_eq]
  refine (E_map (fun k => ((k, [], [], []) : FS K Pt In HX HY)) F.gen _).trans (E_congr _ fun k => ?_)
  exact (E_run_bind (sS F P once uY) (T.via note []) (fun r => endL P once vf r.1 r.2) (k, [], [], []) _).trans
    (E_run_via note (sS F P once uY) T [] (k, [], [], []) (lastL F P once uY vf))

theorem cma_eq (B : Pb → Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)) : cma F vf uY B =
    F.gen.E fun k => ((B (F.pub k)).run (lo F uY k) ([], [])).E (lastR F uY vf k) := by
  refine E_congr _ fun k => ?_
  refine (E_out (((B (F.pub k)).via (signer F k) []).bind fun r => if r.1.1 ∈ r.2 then .ret false else vf (F.pub k) r.1.1 r.1.2)
    ⟨Table HX HY, .pure [], lazy uY⟩ fun b => ind b).trans ((E_pure ([] : Table HX HY) _).trans ?_)
  exact (E_run_bind (lazy uY) ((B (F.pub k)).via (signer F k) []) _ [] _).trans
    (E_run_via (signer F k) (lazy uY) (B (F.pub k)) [] [] (lastR F uY vf k))

theorem last_le (k : K) (o : Pt × In × Out) (t t') (h : Link P once k t t') :
    lastL F P once uY vf (o, t) ≤ lastR F uY vf k (o.2, t'.2) := by
  obtain ⟨l0, k', τ, l1, gv1⟩ := t
  obtain ⟨⟨l, gv⟩, sg, τ'⟩ := t'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  cases h3
  subst h1 h2 h4
  have nn : 0 ≤ lastR F uY vf k' (o.2, (sg, τ)) := E_nonneg _ fun _ => ind_nonneg _
  unfold lastL endL
  rw [E_ask, s_key]
  by_cases c1 : o.1 ∈ gv1
  · rw [if_pos c1]
    dsimp only
    by_cases c2 : P.Signed once l0 o.2.1
    · rw [if_pos c2, E_ret]; exact nn
    · rw [if_neg c2]
      unfold lastR
      dsimp only
      rw [if_neg fun e => c2 (h5 _ e)]
      exact le_of_eq' (E_viaHash F P once uY _ k' τ _ _ fun b => ind b)
  · rw [if_neg c1]; dsimp only; rw [E_ret]; exact nn

/-- **No loss from the scheme with approvals to EUF-CMA**, for one-time and for reusable slots. -/
theorem forge_le_cma (T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)) :
    forge P once vf (F.res P once uY) T ≤ cma F vf uY (toCma T) := by
  rw [forge_eq, cma_eq]
  refine E_mono _ fun k => ?_
  unfold toCma
  rw [E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (toImpl (F.pub k)) (lo F uY k) T ([], []) ([], [])
    fun r => lastR F uY vf k (r.1.2, r.2.2)).symm)
  exact run_sim (Link P once k) (fun s s' q h f f' => link_step F P once uY k s s' q h f f') T _ _
    ⟨rfl, rfl, rfl, rfl, fun _ h => (by cases h)⟩ _ _ (fun o t t' h => last_le F P once uY vf k o t t' h)
    fun r => E_nonneg _ fun _ => ind_nonneg _

end Frm.Ev
