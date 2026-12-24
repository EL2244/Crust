import Rime.Estimates.Repair.Proof.MoveClashFrame
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop
variable {G : Setting} {T : Signer G} {β : Type}

def zroute (h : Home G) : (z : Ora T) → Prog (Z3 T) (V3 T) z.Ans
  | .h (.mend _ gid x) => call (Sum.inl (Spot.mend h gid x) : Z3 T)
  | .h (.identity _) => call (Sum.inl (Spot.fresh (h.getRight?.getD 0) .host) : Z3 T)
  | .h (.run _ V r) => call (Sum.inl (Spot.fresh (h.getRight?.getD 0) (.run V r)) : Z3 T)
  | z => call (Sum.inr (Sum.inl z) : Z3 T)
theorem route_serve (h : Home G) (z : Ora T) (st : Still.State T) :
    (route h z).serve down st = (fun a => (a, st)) <$> zroute h z := by
  rcases z with x | rho | x | y
  · cases x <;> rfl
  all_goals rfl
theorem noDraw_zroute (h : Home G) (z : Ora T) : NoDraw (zroute h z) := by
  rcases z with x | rho | x | y
  · cases x <;> exact fun _ => trivial
  all_goals exact fun _ => trivial
theorem via_serve (h : Home G) (q : X T β) (st : Still.State T) :
    (q.via (route h)).serve down st = (fun a => (a, st)) <$> q.via (zroute h) := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih =>
    refine (Law.serve_bind _ _ _).trans ((congrArg (Prog.bind · _) (route_serve h z st)).trans ?_)
    refine (Law.map_bind _ _ _).trans ?_
    exact (congrArg (Prog.bind _) (funext ih)).trans (Law.bind_assoc _ _ _).symm
theorem text_serve (h : Home G) (q : Y T β) (st : Still.State T) :
    (text h q).serve down st = (fun a => (a, st)) <$> q.run.via (zroute h) := via_serve h q.run st
theorem mem_asked_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (r : (z : Z') → Prog Z V (V' z))
    {p : Prog Z' V' α} {z : Z'} (hz : z ∈ asked (fun z => Hop.eval g (r z)) p) {y : Z} (hy : y ∈ asked g (r z)) :
    y ∈ asked g (p.via r) := by
  induction p with
  | ret a => exact absurd hz List.not_mem_nil
  | draw q k ih => exact ih _ hz
  | ask z' k ih =>
    have e : asked g ((Prog.ask z' k).via r) = asked g ((k (Hop.eval g (r z'))).via r) ++ asked g (r z') :=
      asked_bind g (r z') _
    have hz' : z ∈ asked (fun z => Hop.eval g (r z)) (k (Hop.eval g (r z'))) ++ [z'] := hz
    rw [e]
    rcases List.mem_append.1 hz' with m | m
    · exact List.mem_append_left _ (ih _ m)
    · rw [List.mem_singleton] at m; subst m; exact List.mem_append_right _ hy
abbrev seen (g : Tab3 T) (h : Home G) : (z : Ora T) → z.Ans := fun z => Hop.eval g (zroute h z)
theorem eval_text (g : Tab3 T) (h : Home G) (q : Y T β) (st : Still.State T) :
    Hop.eval g ((text h q).serve down st) = (Hop.eval (seen g h) q.run, st) := by
  rw [text_serve, eval_map, eval_via]
theorem asked_text (g : Tab3 T) (h : Home G) {q : Y T β} (st : Still.State T) {z : Ora T}
    (hz : z ∈ asked (seen g h) q.run) {y : Z3 T} (hy : y ∈ asked g (zroute h z)) :
    y ∈ asked g ((text h q).serve down st) := by
  rw [text_serve, asked_map]; exact mem_asked_via g _ hz hy
theorem noDraw_served (h : Home G) {q : Y T β} (nd : NoDraw q.run) (st : Still.State T) : NoDraw ((text h q).serve down st) := by
  rw [text_serve]; exact noDraw_map _ (noDraw_via nd (noDraw_zroute h))

theorem noDraw_H (x : Point G) : NoDraw (H (T := T) x).run := fun _ => trivial
theorem noDraw_expand (rho : Key) : NoDraw (expandA (T := T) rho).run := fun _ => trivial
theorem noDraw_test (P : Prop) : NoDraw (test (T := T) P).run := by unfold test; split_ifs <;> trivial
theorem noDraw_check (p : Description G) (r : RecoveryData G) : NoDraw (check (T := T) p r).run :=
  noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind (noDraw_H _) fun _ =>
    noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind
      (noDraw_optionForM fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_test _) fun _ =>
      noDraw_optionBind (noDraw_expand _) fun _ => trivial
theorem noDraw_value (z : Root G) : NoDraw (z.value (T := T)).run := by cases z <;> exact noDraw_H _
theorem noDraw_gid (w : Abroad G) : NoDraw (w.gid (T := T)).run := by
  cases w with
  | foreign z V pub => exact noDraw_optionBind (noDraw_value z) fun _ => noDraw_H _
  | corrupt gid => trivial
theorem noDraw_text_check (h : Home G) (p : Description G) (r : RecoveryData G) (st : Still.State T) :
    NoDraw ((text h (check p r)).serve down st) := noDraw_served h (noDraw_check p r) st
theorem noDraw_text_gid (h : Home G) (w : Abroad G) (st : Still.State T) : NoDraw ((text h w.gid).serve down st) :=
  noDraw_served h (noDraw_gid w) st

theorem check_ora (o : (z : Ora T) → z.Ans) (p : Description G) (r : RecoveryData G) {gr : Group G}
    (e : Hop.eval o (check (T := T) p r).run = some gr) :
    gr.gid = o (.h (.group (o (.h (.description p))) r.view (o (.h (.publicValues r.publicValues))))) ∧
    .h (.description p) ∈ asked o (check (T := T) p r).run ∧ .h (.publicValues r.publicValues) ∈ asked o (check (T := T) p r).run ∧
    .h (.group (o (.h (.description p))) r.view (o (.h (.publicValues r.publicValues)))) ∈ asked o (check (T := T) p r).run := by
  unfold check at e ⊢
  by_cases hP : ∀ j, Listed j (r.publicValues.ids j) ∧ (r.certifications j).1.1.length = 32 * secretLength j
  · have t : test (T := T) (∀ j, Listed j (r.publicValues.ids j) ∧ (r.certifications j).1.1.length = 32 * secretLength j) = pure () := if_pos hP
    rw [t, pure_bind] at e ⊢
    refine ⟨?_, List.mem_append_right _ (List.mem_singleton_self _),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
    simp only [eval_optionBind, eval_optionPure, Option.bind_eq_some_iff] at e
    obtain ⟨a, ha, b, hb, gid, hg, _, -, A, -, e⟩ := e
    obtain rfl := Option.some.inj (ha : some (o (.h (.description p))) = some a)
    obtain rfl := Option.some.inj (hb : some (o (.h (.publicValues r.publicValues))) = some b)
    obtain rfl := Option.some.inj (hg : some (o (.h (.group _ r.view _))) = some gid)
    obtain rfl := Option.some.inj e
    rfl
  · have t : test (T := T) (∀ j, Listed j (r.publicValues.ids j) ∧ (r.certifications j).1.1.length = 32 * secretLength j) = failure := if_neg hP
    rw [t, eval_optionBind, eval_optionFail] at e
    cases e
theorem gid_ora (o : (z : Ora T) → z.Ans) (z : Root G) (V pub : Dig) :
    ∃ a : Dig, (match z with | .inl p => a = o (.h (.description p)) | .inr b => a = o (.h (.other b))) ∧
      Hop.eval o ((Abroad.foreign z V pub).gid (T := T)).run = some (o (.h (.group a V pub))) ∧
      .h (rootPt z) ∈ asked o ((Abroad.foreign z V pub).gid (T := T)).run ∧
      .h (.group a V pub) ∈ asked o ((Abroad.foreign z V pub).gid (T := T)).run := by
  cases z with
  | inl p => exact ⟨_, rfl, rfl, List.mem_append_right _ (List.mem_singleton_self _),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  | inr b => exact ⟨_, rfl, rfl, List.mem_append_right _ (List.mem_singleton_self _),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem text_state (g : Tab3 T) (h : Home G) (q : Y T β) (st : Still.State T) :
    (Hop.eval g ((text h q).serve down st)).2 = st := by rw [eval_text]
theorem check_eval (g : Tab3 T) (h : Home G) (p : Description G) (r : RecoveryData G) (st : Still.State T) {gr : Group G}
    {st' : Still.State T} (e : Hop.eval g ((text h (check p r)).serve down st) = (some gr, st')) :
    st' = st ∧ gr.gid = val g (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∧
    pt (.description p) ∈ asked g ((text h (check p r)).serve down st) ∧
    pt (.publicValues r.publicValues) ∈ asked g ((text h (check p r)).serve down st) ∧
    pt (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∈ asked g ((text h (check p r)).serve down st) := by
  rw [eval_text] at e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain ⟨a, b, c, d⟩ := check_ora (seen g h) p r e₁
  exact ⟨e₂.symm, a, asked_text g h st b (List.mem_singleton_self _), asked_text g h st c (List.mem_singleton_self _),
    asked_text g h st d (List.mem_singleton_self _)⟩
theorem gid_value (g : Tab3 T) (h : Home G) (z : Root G) (V pub : Dig) (st : Still.State T) :
    Hop.eval g ((text h (Abroad.foreign z V pub).gid).serve down st) = (some (val g (.group (rootVal g z) V pub)), st) ∧
    pt (rootPt z) ∈ asked g ((text h (Abroad.foreign z V pub).gid).serve down st) ∧
    pt (.group (rootVal g z) V pub) ∈ asked g ((text h (Abroad.foreign z V pub).gid).serve down st) := by
  obtain ⟨a, ha, e, b, c⟩ := gid_ora (seen g h) z V pub
  rw [eval_text, e]
  cases z <;> subst ha <;>
    exact ⟨rfl, asked_text g h st b (List.mem_singleton_self _), asked_text g h st c (List.mem_singleton_self _)⟩

theorem check_step (g : Tab3 T) (h : Home G) (p : Description G) (r : RecoveryData G) (st : Still.State T) :
    NoDraw ((text h (check p r)).serve down st) ∧ (Hop.eval g ((text h (check p r)).serve down st)).2 = st ∧
    ∀ gr, (Hop.eval g ((text h (check p r)).serve down st)).1 = some gr →
      gr.gid = val g (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∧
      pt (.description p) ∈ asked g ((text h (check p r)).serve down st) ∧
      pt (.publicValues r.publicValues) ∈ asked g ((text h (check p r)).serve down st) ∧
      pt (.group (val g (.description p)) r.view (val g (.publicValues r.publicValues))) ∈ asked g ((text h (check p r)).serve down st) :=
  ⟨noDraw_text_check h p r st, text_state g h _ st, fun _ e => (check_eval g h p r st (Prod.ext e rfl)).2⟩
theorem gid_step (g : Tab3 T) (h : Home G) (z : Root G) (V pub : Dig) (st : Still.State T) :
    NoDraw ((text h (Abroad.foreign z V pub).gid).serve down st) ∧
    (Hop.eval g ((text h (Abroad.foreign z V pub).gid).serve down st)).1 = some (val g (.group (rootVal g z) V pub)) ∧
    (Hop.eval g ((text h (Abroad.foreign z V pub).gid).serve down st)).2 = st ∧
    pt (rootPt z) ∈ asked g ((text h (Abroad.foreign z V pub).gid).serve down st) ∧
    pt (.group (rootVal g z) V pub) ∈ asked g ((text h (Abroad.foreign z V pub).gid).serve down st) :=
  let ⟨a, b, c⟩ := gid_value g h z V pub st
  ⟨noDraw_text_gid h _ st, congrArg Prod.fst a, congrArg Prod.snd a, b, c⟩

theorem watch_root (z : Root G) : watch (T := T) (pt (rootPt z)) = true := by cases z <;> rfl
end Rime.Estimates.Repair.Moves.Clash
