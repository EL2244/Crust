import Frm.ConDropDef
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (uY : List HY)
abbrev Log (Pt In Rep : Type) := List (Pt × Ctx Pt In Rep)
def Pass (P : Pol Pt) (l : Log Pt In Rep) (c : Ctx Pt In Rep) : Prop := ∀ j ∈ c.1, P.cor j = true ∨ (j, c) ∈ l
noncomputable def tgH (P : Pol Pt) : Step (Log Pt In Rep) (TgH Pt (Ctx Pt In Rep)) Bool := (tags P.cor (Ctx Pt In Rep)).hon

theorem loH_l (P : Pol Pt) (l : Log Pt In Rep) (τ : Table HX HY) (q) :
    loH P uY (l, τ) (.inl q) = (tgH P l q).map fun r => (.inl r.1, (r.2, τ)) := rfl
theorem loH_r (P : Pol Pt) (l : Log Pt In Rep) (τ : Table HX HY) (x) :
    loH P uY (l, τ) (.inr x) = (lazy uY τ x).map fun r => (.inr r.1, (l, r.2)) := rfl
theorem loA_r (P : Pol Pt) (l : Log Pt In Rep) (τ : Table HX HY) (x) :
    loA P uY (l, τ) (.inr x) = (lazy uY τ x).map fun r => (.inr r.1, (l, r.2)) := rfl
theorem loA_l (P : Pol Pt) (l : Log Pt In Rep) (τ : Table HX HY) (u) :
    loA P uY (l, τ) (.inl u) = (Dist.pure (l, l)).map fun r => (.inl r.1, (r.2, τ)) := rfl
theorem tg_send (P : Pol Pt) (l : Log Pt In Rep) (i x) : tgH P l (.send i x) = .pure (true, (i, x) :: l) := rfl
theorem tg_check (P : Pol Pt) (l : Log Pt In Rep) (j x) : tgH P l (.check j x) = .pure (decide (P.cor j = true ∨ (j, x) ∈ l), l) := by
  unfold tgH tags; dsimp only; congr
theorem lo_L (P : Pol Pt) {α : Type} (T : Prog (TgH Pt (Ctx Pt In Rep)) Bool α) (l : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((inL T).run (loH P uY) (l, τ)).E G = (T.run (tgH P) l).E fun r => G (r.1, (r.2, τ)) :=
  E_inL (st := loH P uY) (s1 := tgH P) (fun l => (l, τ)) (fun _ _ _ => by rw [loH_l, E_map]) T l G
theorem lo_R (P : Pol Pt) {α : Type} (T : Prog HX HY α) (l : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((inR T).run (loH P uY) (l, τ)).E G = (T.run (lazy uY) τ).E fun r => G (r.1, (l, r.2)) :=
  E_inR (st := loH P uY) (s1 := lazy uY) (fun τ => (l, τ)) (fun _ _ _ => by rw [loH_r, E_map]) T τ G
theorem chk (P : Pol Pt) (c : Ctx Pt In Rep) (W : List Pt) (l : Log Pt In Rep) (G) :
    ((checkEach (fun _ => c) W).run (tgH P) l).E G = G (decide (∀ j ∈ W, P.cor j = true ∨ (j, c) ∈ l), l) := by
  induction W with
  | nil => exact (E_ret _ _ _ _).trans (by simp)
  | cons j W ih =>
    refine (E_ask _ _ _ _ _).trans ?_
    rw [tg_check, E_pure]
    by_cases e : P.cor j = true ∨ (j, c) ∈ l
    · simp only [e, decide_true, if_true, ih, List.mem_cons, forall_eq_or_imp, true_and]
    · simp only [e, decide_false, Bool.false_eq_true, if_false, E_ret, List.mem_cons, forall_eq_or_imp, false_and]
theorem snd (P : Pol Pt) (i k s a n) (c : Ctx Pt In Rep) (l : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((send L i k s a n c).run (loH P uY) (l, τ)).E G = ((L.step k.1 i c.1 c.2.1 n k.2 c.2.2).prog.run (lazy uY) τ).E fun r =>
      G ((.msg r.1, { s with run := put s.run a (some c) }), ((i, c) :: l, r.2)) :=
  (E_run_bind _ _ _ _ _).trans ((lo_R uY P _ l τ _).trans (E_congr _ fun _ => (E_run_map _ _ _ _ _).trans
    ((lo_L uY P _ l _ _).trans ((E_call _ _ _ _).trans (by rw [tg_send, E_pure])))))
theorem gate (P : Pol Pt) (c : Ctx Pt In Rep) (l : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((if L.echo c.2.2.length then inL (checkEach (fun _ => c) c.1) else .ret true : TP Pt In Rep HX HY Bool).run (loH P uY) (l, τ)).E G =
      G (decide (L.echo c.2.2.length = true → Pass P l c), (l, τ)) := by
  by_cases e : L.echo c.2.2.length = true
  · rw [if_pos e, lo_L, chk]; simp only [e, forall_const, Pass]
  · rw [if_neg e, E_ret]; simp [e]

theorem act_two (P P' : Pol Pt) (ok i k ap) (s : LSt Pt In N Rep) (x : LAct Pt In Rep) (l l' : Log Pt In Rep) (τ : Table HX HY) (F F')
    (pass : ∀ a r c, x = .reply a r → s.run a = some c → L.echo c.2.2.length = true → (Pass P l c ↔ Pass P' l' c))
    (quiet : ∀ o s', (∀ z, o ≠ .msg z) → s'.run = s.run → F ((o, s'), (l, τ)) ≤ F' ((o, s'), (l', τ)))
    (loud : ∀ z y τ', after s.run x = some y → F ((.msg z, { s with run := put s.run y.1 (some y.2) }), ((i, y.2) :: l, τ')) ≤
      F' ((.msg z, { s with run := put s.run y.1 (some y.2) }), ((i, y.2) :: l', τ'))) :
    ((act L ok i k ap s x).run (loH P uY) (l, τ)).E F ≤ ((act L ok i k ap s x).run (loH P' uY) (l', τ)).E F' := by
  have no : ((Prog.ret (.no, s)).run (loH P uY) (l, τ)).E F ≤ ((Prog.ret (.no, s)).run (loH P' uY) (l', τ)).E F' :=
    le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (quiet _ _ (fun _ => nofun) rfl)
  cases x with
  | draw a =>
    simp only [act]; split
    · simp only [E_coin, E_ret]; exact E_mono _ fun n => quiet _ _ (fun _ => nofun) rfl
    · exact no
  | begin a W m r =>
    simp only [act]; split
    · split
      · rw [snd, snd]; exact E_mono _ fun z => loud _ (a, (W, m, [r])) _ rfl
      · exact no
    · exact no
  | reply a r =>
    simp only [act]; split
    · next n c _ hc =>
      rw [E_run_bind, E_run_bind, gate, gate]
      have e : (L.echo c.2.2.length = true → Pass P l c) ↔ (L.echo c.2.2.length = true → Pass P' l' c) :=
        ⟨fun h e => (pass a r c rfl hc e).1 (h e), fun h e => (pass a r c rfl hc e).2 (h e)⟩
      by_cases g : L.echo c.2.2.length = true → Pass P l c
      · simp only [decide_eq_true g, decide_eq_true (e.1 g), if_true]
        rw [snd, snd]; exact E_mono _ fun z => loud _ (a, (c.1, c.2.1, c.2.2 ++ [r])) _ (by simp only [after, hc, Option.map_some])
      · simp only [decide_eq_false g, decide_eq_false fun h => g (e.2 h), Bool.false_eq_true, if_false]; exact no
    · exact no

theorem act_fail (P : Pol Pt) (ok i k ap) (s : LSt Pt In N Rep) (a r c) (l : Log Pt In Rep) (τ : Table HX HY) (F)
    (hc : s.run a = some c) (e : L.echo c.2.2.length = true) (h : ¬ Pass P l c) :
    ((act L ok i k ap s (.reply a r)).run (loH P uY) (l, τ)).E F = F ((.no, s), (l, τ)) := by
  simp only [act]; split
  · next n c' _ hc' =>
    cases hc.symm.trans hc'
    rw [E_run_bind, gate]
    simp only [decide_eq_false fun g : L.echo c.2.2.length = true → Pass P l c => h (g e), Bool.false_eq_true, if_false, E_ret]
  · exact E_ret _ _ _ _

variable (P P' : Pol Pt) (Y : Split Pt A X Pb S)
theorem m_hashA (x : HX) (c : CSt Pt In N Rep A X) (l : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((inR (inR (call x))).run (mA L P' Y uY) (c, (l, τ))).E G = (lazy uY τ x).E fun r => G (r.1, (c, (l, r.2))) :=
  (E_inR (st := mA L P' Y uY) (s1 := loA P' uY) (fun l => (c, l)) (fun _ _ _ => E_map _ _ _) _ (l, τ) G).trans
    ((E_inR (st := loA P' uY) (s1 := lazy uY) (fun τ => (l, τ)) (fun _ _ _ => by rw [loA_r, E_map]) _ τ _).trans (E_call _ _ _ _))
theorem own_run {α : Type} (T : TP Pt In Rep HX HY α) (c : CSt Pt In N Rep A X) (l l' : Log Pt In Rep) (τ : Table HX HY) (G) :
    ((T.via (own (A := A) (Im := Im) (Msg := Msg) (Pb := Pb) P.cor) l).run (mA L P' Y uY) (c, (l', τ))).E G =
      (T.run (loH P uY) (l, τ)).E fun r => G ((r.1, r.2.1), (c, (l', r.2.2))) := by
  induction T generalizing l τ with
  | ret x => exact (E_ret _ _ _ _).trans (E_ret (loH P uY) x (l, τ) fun r => G ((r.1, r.2.1), (c, (l', r.2.2)))).symm
  | coin d k ih => exact (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b l τ).trans (E_coin (loH P uY) d _ _ _).symm)
  | ask q k ih =>
    refine (E_run_bind _ _ _ _ _).trans (Eq.trans ?_ (E_ask (loH P uY) _ _ _ _).symm)
    rcases q with (⟨i, x⟩ | ⟨j, x⟩) | x
    · rw [loH_l, E_map, tg_send, E_pure]; exact (E_ret _ _ _ _).trans (ih _ _ _)
    · rw [loH_l, E_map, tg_check, E_pure]; exact (E_ret _ _ _ _).trans (ih _ _ _)
    · refine (E_run_map _ _ _ _ _).trans ((m_hashA L uY P' Y x c l' τ _).trans ?_)
      rw [loH_r, E_map]; exact E_congr _ fun r => ih _ _ _

end Frm.Con
