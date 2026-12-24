import Frm.GameSecDef
import Frm.CmaAbs
namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Ev
variable {Pt Pb In HX HY K Out Q Y A C A' C' α : Type}

theorem run_eq {σ σ' Q X : Type} {st : Step σ Q X} {st' : Step σ' Q X} (Rel : σ → σ' → Prop)
    (h : ∀ s s' q, Rel s s' → ∀ (f : X × σ → Rat) (f' : X × σ' → Rat), (∀ a t t', Rel t t' → f (a, t) = f' (a, t')) →
      (st s q).E f = (st' s' q).E f') (T : Prog Q X α) (s : σ) (s' : σ') (r : Rel s s') (g : α × σ → Rat) (g' : α × σ' → Rat)
    (hg : ∀ x t t', Rel t t' → g (x, t) = g' (x, t')) : (T.run st s).E g = (T.run st' s').E g' := by
  induction T generalizing s s' with
  | ret x => simp only [Prog.run, E_pure]; exact hg x s s' r
  | ask q k ih => simp only [Prog.run, E_bind]; exact h s s' q r _ _ fun a t t' ht => ih a t t' ht
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b s s' r

variable (G : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool) (k : K) (b : Bool)
abbrev CT (Pt In Q Y : Type) := List (Appr Pt In) × Option (Q × Y)
section
variable (R : Res (SH Pt In HX) (SB Pb HY) A C) (t : CT Pt In Q Y) (s : R.σ)
theorem c_hon (h f) : (((G.challenger P once k b).on R).sys.step (t, s) (.inl h)).E f =
    (R.hon s h).E fun r => f (.inl r.1, ((keep t.1 h, t.2), r.2)) :=
  (E_map _ _ _).trans ((E_wrap (G.challenger P once k b).hon R.hon t s h _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _)))
theorem c_chal (q f) : (((G.challenger P once k b).on R).sys.step (t, s) (.inr (.inl (.chal q)))).E f =
    ((hashH (G.once k b q t.2)).run R.hon s).E fun r => f (.inr (.inl (.inl r.1.2)), ((t.1, some r.1), r.2)) := by
  simp only [E_map]; exact (E_wrap (G.challenger P once k b).net R.hon t s (.chal q) _).trans (E_run_map _ _ _ _ _)
theorem c_void (f) : (((G.challenger P once k b).on R).sys.step (t, s) (.inr (.inl .void))).E f =
    f (.inr (.inl (.inr (decide (G.Void t.2 (P.Signed once t.1))))), (t, s)) := by
  simp only [E_map]; exact (E_wrap (G.challenger P once k b).net R.hon t s .void _).trans (E_ret _ _ _ _)
theorem c_adv (a f) : (((G.challenger P once k b).on R).sys.step (t, s) (.inr (.inr a))).E f =
    (R.adv s a).E fun r => f (.inr (.inr r.1), (t, r.2)) := by simp only [E_map]
end
noncomputable def endG (g : Bool) (t : CT Pt In Q Y) : Rat := ind (g && !decide (G.Void t.2 (P.Signed once t.1)))
theorem fair_run (R : Res (SH Pt In HX) (SB Pb HY) A C) (T : Guess Pt Pb In HX HY Q Y A C) :
    (T.fair.out ((G.challenger P once k b).on R).sys).Pr id = R.init.E fun s =>
      (T.run ((G.challenger P once k b).on R).sys.step (([], none), s)).E fun r => endG G P once r.1 r.2.1 := by
  refine (Comp.E_out _ _ _).trans ((E_map _ _ _).trans (E_congr _ fun s => ?_))
  refine (E_run_bind _ _ _ _ _).trans (E_congr _ fun ⟨g, t, s⟩ => ?_)
  exact (E_ask _ _ _ _ _).trans ((c_void G P once k b R t s _).trans (E_ret _ _ _ _))

variable (F : Alg K Pb In Out HX HY) (uY : List HY)
theorem E_hashH (U : Prog HX HY α) (τ : Table HX HY) (l g) (f) :
    ((hashH U).run (F.res P once uY).hon (k, τ, l, g)).E f = (U.run (lazy uY) τ).E fun r => f (r.1, (k, r.2, l, g)) := by
  induction U generalizing τ with
  | ret x => simp only [hashH, Prog.run, E_pure]
  | ask x c ih =>
    simp only [hashH, E_ask]
    refine (E_ask (F.res P once uY).hon _ _ (k, τ, l, g) f).trans ?_
    refine (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), ((k, r.2, l, g) : FS K Pt In HX HY))) (lazy uY τ x) _).trans ?_
    exact E_congr _ fun r => ih r.1 r.2
  | coin d c ih => simp only [hashH, Prog.run, E_bind]; exact E_congr _ fun b => ih b τ

abbrev OS (In Q Y HX HY : Type) := (List In × Option (Q × Y)) × Table HX HY
noncomputable def lo : Step (OS In Q Y HX HY) (HX ⊕ In ⊕ Q) (HY ⊕ Out ⊕ Y) := wrap (G.oracles F k b) (lazy uY)
theorem lo_hash (s τ) (x : HX) (f) : ((inL (call x)).run (lo G k b F uY) (s, τ)).E f = (lazy uY τ x).E fun r => f (r.1, (s, r.2)) := by
  simp only [inL, call, E_ask, lo, E_wrap, oracles, E_run_map, E_ret]
theorem lo_eval (s τ) (m : In) (f) : ((inR (inL (call m))).run (lo G k b F uY) (s, τ)).E f =
    ((F.eval k m).run (lazy uY) τ).E fun r => f (r.1, ((m :: s.1, s.2), r.2)) := by
  simp only [inL, inR, call, E_ask, lo, E_wrap, oracles, E_run_map, E_ret]
theorem lo_chal (s τ) (q : Q) (f) : ((inR (inR (call q))).run (lo G k b F uY) (s, τ)).E f =
    ((G.once k b q s.2).run (lazy uY) τ).E fun r => f (r.1.2, ((s.1, some r.1), r.2)) := by
  simp only [inL, inR, call, E_ask, lo, E_wrap, oracles, E_run_map, E_ret]

def Link (a : CT Pt In Q Y × FS K Pt In HX HY) (z : St Pt In Q Y × OS In Q Y HX HY) : Prop :=
  a = ((z.1.appr, z.1.c), (k, z.2.2, z.1.appr, z.1.given)) ∧ z.2.1.2 = z.1.c ∧ ∀ m ∈ z.2.1.1, P.Signed once z.1.appr m
theorem link_step (a z) (q) (h : Link P once k a z) (f f') (hf : ∀ x t t', Link P once k t t' → f (x, t) = f' (x, t')) :
    (((G.challenger P once k b).on (F.res P once uY)).sys.step a q).E f =
      (wrap (G.answer P once (F.pub k)) (lo G k b F uY) z q).E f' := by
  obtain ⟨⟨l, gv, c⟩, ⟨sg, c'⟩, τ⟩ := z
  obtain ⟨rfl, h4, h5⟩ := h
  dsimp only at h4 h5 ⊢
  subst h4
  rw [E_wrap]
  rcases q with (x | a | i) | (q | _) | (x | _ | _ | i | m)
  · refine (c_hon G P once k b _ _ _ _ _).trans ?_
    simp only [answer, E_run_map, lo_hash, Alg.res, E_map]
    exact E_congr _ fun r => hf _ _ _ ⟨rfl, rfl, h5⟩
  · refine (c_hon G P once k b _ _ _ _ _).trans ?_
    simp only [answer, E_ret, Alg.res, E_pure]
    exact hf _ _ _ ⟨rfl, rfl, fun m hm => Std.signed_cons (h5 m hm) a⟩
  · refine (c_hon G P once k b _ _ _ _ _).trans ?_
    simp only [answer, E_ret, Alg.res, E_pure]
    exact hf _ _ _ ⟨rfl, rfl, h5⟩
  · refine (c_chal G P once k b _ _ _ _ _).trans ((E_hashH P once k F uY _ _ _ _ _).trans ?_)
    simp only [answer, E_run_map, lo_chal]
    cases c' <;> simp only [Sec.once, E_run_map, E_ret]
    · exact E_congr _ fun r => hf _ _ _ ⟨rfl, rfl, h5⟩
    · exact hf _ _ _ ⟨rfl, rfl, h5⟩
  · refine (c_void G P once k b _ _ _ _).trans ?_
    simp only [answer, E_ret]
    exact hf _ _ _ ⟨rfl, rfl, h5⟩
  all_goals refine (c_adv G P once k b _ _ _ _ _).trans ?_
  · simp only [answer, E_run_map, lo_hash, Alg.res, E_map]
    exact E_congr _ fun r => hf _ _ _ ⟨rfl, rfl, h5⟩
  · simp only [answer, E_ret, Alg.res, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h5⟩
  · simp only [answer, E_ret, Alg.res, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h5⟩
  · simp only [answer, E_ret, Alg.res, E_pure]; exact hf _ _ _ ⟨rfl, rfl, h5⟩
  · simp only [answer, Alg.res]
    split
    · next s =>
      simp only [E_run_map, lo_eval, E_map]
      exact E_congr _ fun r => hf _ _ _ ⟨rfl, rfl, fun m' hm => (List.mem_cons.1 hm).elim (fun e => e ▸ s) (h5 m')⟩
    · rw [E_run_fail]; exact E_zero_dist _

/-- **No loss from the scheme with approvals to the single-party game.** -/
theorem real_res (T : Guess Pt Pb In HX HY Q Y (FA Pt In HX) (FC Pt Pb In Out HY)) :
    G.real P once F.gen (fun k => (F.at k).res P once uY) T b = G.single F uY (G.toSingle P once T) b := by
  refine E_congr _ fun k => (fair_run G P once k b _ T).trans ?_
  refine (E_map (fun k => ((k, [], [], []) : FS K Pt In HX HY)) (.pure k) _).trans ((E_pure _ _).trans ?_)
  refine Eq.trans ?_ ((Comp.E_out _ ⟨Table HX HY, .pure [], lazy uY⟩ _).trans ((E_pure _ _).trans ((E_run_map _ _ _ _ _).trans
    (E_run_via (G.oracles F k b) (lazy uY) _ ([], none) [] fun r => ind (r.1 && !decide (G.Void r.2.1.2 (· ∈ r.2.1.1))))))).symm
  unfold toSingle
  rw [E_run_map]
  refine Eq.trans ?_ (E_run_via (G.answer P once (F.pub k)) (lo G k b F uY) T {} (([], none), []) fun r =>
    ind ((r.1 && !decide (G.Void r.2.1.c (P.Signed once r.2.1.appr))) && !decide (G.Void r.2.2.1.2 (· ∈ r.2.2.1.1)))).symm
  refine run_eq (Link P once k) (fun s s' q h => link_step G P once k b F uY s s' q h) T _ ({}, (([], none), []))
    ⟨rfl, rfl, fun _ h => by cases h⟩ _ _ ?_
  rintro g _ ⟨t, ⟨sg, c⟩, τ⟩ ⟨rfl, e, h⟩
  dsimp only at e h ⊢
  subst e
  unfold endG
  by_cases v : G.Void t.c (P.Signed once t.appr)
  · simp [v]
  · have : ¬ G.Void t.c (· ∈ sg) := fun ⟨q, y, m, a, c, d⟩ => v ⟨q, y, m, a, c, h m d⟩
    simp [v, this]

theorem run_abs (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) A C) (T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α)
    (u : S.τ) (s : I.σ) (f : α × (S.τ × I.σ) → Rat) : (T.run (S.on I).sys.step (u, s)).E f =
      ((T.via (absStep S) u).run I.sys.step s).E fun r => f (r.1.1, (r.1.2, r.2)) := by
  rw [E_run_via]
  refine run_eq (· = ·) ?_ T _ _ rfl _ _ fun _ _ _ e => e ▸ rfl
  rintro _ ⟨u, s⟩ q rfl f f' hf
  rw [show f = f' from funext fun ⟨a, t⟩ => hf a t t rfl, E_wrap]
  cases q with
  | inl h => rw [absStep, E_run_map, call_inL]; simp only [E_map]
  | inr a => rw [absStep, E_run_map, run_inR]; simp only [E_map, E_wrap]
/-- Running the fair game against a right-extended simulator on `I` equals running the guess with that simulator absorbed into it. -/
theorem fair_absorb (S : Simu A' C' A C) (I : Res (SH Pt In HX) (SB Pb HY) (CN Q ⊕ A) ((Y ⊕ Bool) ⊕ C))
    (T : Guess Pt Pb In HX HY Q Y A' C') (g) :
    (T.fair.out ((S.right _ _).on I).sys).E g = (Guess.fair ((S.right (CN Q) (Y ⊕ Bool)).absorb T) |>.out I.sys).E g := by
  rw [Comp.E_out, Comp.E_out, absorb_eq]
  refine (E_map _ _ _).trans (E_congr _ fun s => ?_)
  unfold Guess.fair
  rw [E_run_bind, E_run_bind, E_run_map]
  refine (run_abs (S.right _ _) I T _ s _).trans (E_congr _ fun ⟨⟨x, u⟩, s⟩ => ?_)
  rw [E_ask, E_ask]
  refine (sys_inr ((S.right _ _).on I) (u, s) _ _).trans ((E_wrap (S.right _ _).step I.adv u s (.inl .void) _).trans ?_)
  refine (E_run_map I.adv (inL (call CN.void)) _ s _).trans (Eq.trans ?_ (sys_inr I s _ _).symm)
  simp only [inL, call, E_ask]
  refine E_congr _ fun r => ?_
  rcases r with ⟨(_ | _) | _, _⟩ <;> simp only [inL, E_ret, E_run_fail]

end Frm.Sec
