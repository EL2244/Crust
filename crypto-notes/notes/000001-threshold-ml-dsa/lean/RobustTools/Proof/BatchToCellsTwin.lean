import RobustTools.Proof.BatchToCellsTwinLow
import RobustTools.Proof.BatchToEngineFront
/-! The layer with reads against the layer on its tables, act by act and for whole runs. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α β α' β' : Type} {b : Bool} {w : G.Table}
  {cur : G.Dg → Option G.Table} {k : Option (G.Program → G.Table)} {s : RS G × Tb₁ E} {t : LowB E}

structure Lo (w : G.Table) (cur : G.Dg → Option G.Table) (k : Option (G.Program → G.Table)) (s : RS G × Tb₁ E) (t : LowB E) : Prop where
  (real : s.1.1.1 = plugR t.1.1 w) (aux : s.1.2 = t.1.2) (deep : Dp w cur s.2 s.1.1.2 t.2)
  (sp : ∀ rid, cur rid ≠ none → t.1.2.spoiled rid) (kn : Known t.1.1) (known : t.1.1.known = k)
variable (X M b) in
def Tw (P : α → RS G × Tb₁ E → β → LowB E → Prop) (p : Prog (Ask₁ E) (Ans₁ E) α) (p' : Prog (AskM E) (AnsM E) β) (s : RS G × Tb₁ E)
    (t : LowB E) : Prop := Twin (fun r r' => P r.1 r.2 r'.1 r'.2) (lawWith (below X M) p s) (lawWith (belowB X M b) p' t)
section Tools
variable {P : α → RS G × Tb₁ E → β → LowB E → Prop} {P' : α' → RS G × Tb₁ E → β' → LowB E → Prop} {p : Prog (Ask₁ E) (Ans₁ E) α}
  {p' : Prog (AskM E) (AnsM E) β}
theorem Tw.pure {a a'} (h : P a s a' t) : Tw X M b P (pure a) (pure a') s t := Twin.pure h
theorem Tw.bind {f : α → Prog (Ask₁ E) (Ans₁ E) α'} {f' : β → Prog (AskM E) (AnsM E) β'} (c : Tw X M b P p p' s t)
    (h : ∀ a s a' t, P a s a' t → Tw X M b P' (f a) (f' a') s t) : Tw X M b P' (p >>= f) (p' >>= f') s t := by
  unfold Tw
  rw [lawWith_seq, lawWith_seq]
  exact Twin.bind c fun r r' e => h _ _ _ _ e
theorem Tw.map {f : α → α'} {f' : β → β'} (c : Tw X M b P p p' s t) (h : ∀ a s a' t, P a s a' t → P' (f a) s (f' a') t) :
    Tw X M b P' (f <$> p) (f' <$> p') s t := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact c.bind fun _ _ _ _ e => .pure (h _ _ _ _ e)
theorem Tw.mono {P₂ : α → RS G × Tb₁ E → β → LowB E → Prop} (c : Tw X M b P p p' s t) (h : ∀ a s a' t, P a s a' t → P₂ a s a' t) :
    Tw X M b P₂ p p' s t := Twin.mono c fun _ _ => h _ _ _ _
theorem Tw.ite {c c' : Prop} [Decidable c] [Decidable c'] {q q'} (e : c ↔ c') (h : c' → Tw X M b P p p' s t) (h' : ¬ c' → Tw X M b P q q' s t) :
    Tw X M b P (if c then p else q) (if c' then p' else q') s t := by
  by_cases z : c'
  · rw [if_pos z, if_pos (e.2 z)]; exact h z
  · rw [if_neg z, if_neg (mt e.1 z)]; exact h' z
end Tools
/-- Equal answers, and the same tables. -/
abbrev Eqv (w : G.Table) (cur : G.Dg → Option G.Table) (k : Option (G.Program → G.Table)) (a : α) (s : RS G × Tb₁ E) (a' : α) (t : LowB E) : Prop :=
  a = a' ∧ Lo w cur k s t

theorem tw_sample (l : PMF α) (h : Lo w cur k s t) : Tw X M b (Eqv w cur k) (sample l) (sample l) s t :=
  (Twin.refl l).map _ _ fun _ _ e => ⟨e, h⟩
/-- The call names no streams and spoils nothing. -/
def Still (c : Plus G) : Prop := (∀ o, knownAfter c o = o) ∧ ∀ P rid, c ≠ .spoil P rid
theorem tw_up (c : Plus G) (h : Lo w cur k s t) (fr : ∀ P rid, c = .spoil P rid → cur rid = none) :
    Tw X M b (fun a s a' t => a = a' ∧ Lo w cur (knownAfter c k) s t ∧ Post c a' t.1) (up₁ c) (upM c) s t := by
  obtain ⟨⟨⟨_, T⟩, _⟩, U⟩ := s
  obtain ⟨⟨r, a⟩, d⟩ := t
  obtain ⟨e₁, e₂, dp, sp, kn, e₃⟩ := h
  dsimp only at e₁ e₂ e₃ dp sp kn
  subst e₁ e₂ e₃
  unfold Tw
  rw [up₁, upM, lawWith_call, lawWith_call]
  exact (twin_plus (b := b) c r _ dp sp kn fr).map _ _ fun x y e => ⟨e.ans, ⟨e.real, e.aux, e.deep, fun n z => e.sp n (sp n z), e.kn, e.known⟩, e.post⟩
theorem tw_up' (c : Plus G) (hc : Still c) (h : Lo w cur k s t) : Tw X M b (Eqv w cur k) (up₁ c) (upM c) s t :=
  (tw_up c h fun P rid e => absurd e (hc.2 P rid)).mono fun _ _ _ _ e => ⟨e.1, hc.1 k ▸ e.2.1⟩
theorem tw_hash' (z : E.Hash) (h : Lo w cur k s t) : Tw X M b (Eqv w cur k) (hash₁ z) (hashM z) s t := by
  obtain ⟨r, ⟨T, U⟩, d⟩ := t
  obtain ⟨s, _⟩ := s
  obtain rfl : U = _ := h.deep.tb
  unfold Tw
  rw [hash₁, hashM, lawWith_call, lawWith_call]
  simp only [below, belowB, under, middle, lawWith_map, lawWith_call, deep, outer, Lock.beside, PMF.map_comp]
  exact (Twin.refl _).map _ _ fun x _ e => e ▸ ⟨rfl, h.real, h.aux, ⟨h.deep.tape, rfl, h.deep.w, h.deep.cur⟩, h.sp, h.kn, h.known⟩
theorem boxM_law (x : BoxAsk E) (t : LowB E) :
    lawWith (belowB X M b) (boxM x) t = (Cells.box (split G) b x t.2.2).map fun r => (r.1, t.1, t.2.1, r.2) := by
  rw [boxM, lawWith_call]
  simp only [belowB, under, middle, lawWith_map, box_law, PMF.map_comp]; rfl
theorem tw_read (n S) (j : Kd) (φ : G.Table → Ty E j) (h : Lo w cur k s t) :
    Tw X M b (Eqv w cur k) (pure (φ ((cur n).getD w))) (boxM (.read n S j φ)) s t := by
  unfold Tw
  rw [boxM_law, Cells.box, PMF.pure_map, h.deep.table]
  exact .pure ⟨rfl, h.real, h.aux, h.deep.read _ _ _, h.sp, h.kn, h.known⟩
theorem tw_via {Z : Type} {V : Z → Type} {f : (z : Z) → Prog (Ask₁ E) (Ans₁ E) (V z)} {f' : (z : Z) → Prog (AskM E) (AnsM E) (V z)}
    (e : ∀ z s t, Lo w cur k s t → Tw X M b (Eqv w cur k) (f z) (f' z) s t) (p : Prog Z V α) (h : Lo w cur k s t) :
    Tw X M b (Eqv w cur k) (p.via f) (p.via f') s t := by
  unfold Tw
  rw [lawWith_via, lawWith_via]
  exact Twin.run e p h
theorem tw_owned (n : G.Dg) (p : Mixed E α) (h : Lo w cur k s t) : Tw X M b (Eqv w cur k)
    (fixedAt (fun z => up₁ (.hash z)) ((cur n).getD w) p) (owned (fun z => upM (.hash z)) boxM n p) s t :=
  tw_via (fun | .inl z, _, _, h => tw_up' (.hash z) ⟨fun _ => rfl, nofun⟩ h | .inr r, _, _, h => tw_read n r.S r.k r.φ h) p h

/-- The state of the layer with the tables of spoiled batches. -/
def plugS (w : G.Table) (cur : G.Dg → Option G.Table) (x : E.Sim) : E.Sim :=
  { x with world := fun rid => (x.world rid).map fun y => (((cur rid).getD w).mix y.1, y.2) }
def Flat (b : Bool) (w : G.Table) (cur : G.Dg → Option G.Table) (W : G.Dg → Option (G.Table × G.Cars × G.Track)) : Prop :=
  (b = false → ∀ n, (cur n).getD w = w) ∧ ∀ n, W n = none → cur n = none
def Inn (b : Bool) (a : α × E.Sim × Prop) (s : RS G × Tb₁ E) (a' : α × E.Sim × Prop) (t : LowB E) : Prop :=
  ∃ w cur, Lo w cur a'.2.1.base.known s t ∧ Flat b w cur a'.2.1.world ∧ a = (a'.1, plugS w cur a'.2.1, a'.2.2)
def Rel (b : Bool) (x : Hy E) (s : RS G × Tb₁ E) (x' : Hy E) (t : LowB E) : Prop :=
  ∃ w cur, Lo w cur x'.sim.base.known s t ∧ Flat b w cur x'.sim.world ∧ x = ⟨plugS w cur x'.sim, x'.flag, x'.odd⟩
abbrev Out (b : Bool) (a : α × Hy E) (s : RS G × Tb₁ E) (a' : α × Hy E) (t : LowB E) : Prop := a.1 = a'.1 ∧ Rel b a.2 s a'.2 t
def redrawOf (b : Bool) : (G.Table → Prop) → G.Program → E.Sim → Prog (Ask₁ E) (Ans₁ E) G.Table := if b then drawn else truly peek₁

variable {x : E.Sim}
theorem world_plug (rid : G.Dg) : (plugS w cur x).world rid = none ↔ x.world rid = none := by simp [plugS]
theorem table_plug (P : G.Program) (rid : G.Dg) : (plugS w cur x).table P rid = tableB x P rid ((cur rid).getD w) := by
  simp only [Extra.Sim.table, plugS, tableB]; cases x.world rid <;> rfl
theorem offset_plug (T c P v) : (plugS w cur x).offset X T c P v = x.offset X T c P v := rfl
theorem blinded_plug (P v y β) : (plugS w cur x).blinded P v y β = weighed x v (testedOn (E := E) P v y) β := rfl
theorem goal_plug (P : G.Program) (v : G.View) :
    spoiledGoal X P v (plugS w cur x) = goalOf X P v x (deltaOf x P v ((cur v.rid).getD w)) := by
  funext c
  unfold spoiledGoal goalOf deltaOf
  rw [show (plugS w cur x).world v.rid = (x.world v.rid).map fun y => (((cur v.rid).getD w).mix y.1, y.2) from rfl]
  cases x.world v.rid with
  | none => rfl
  | some y => simp only [Option.map_some, Option.getD_some, offset_plug, blinded_plug, show (plugS w cur x).shown = x.shown from rfl]
theorem unveils_plug (sums) (u : Course G) : unveilsH X sums u (plugS w cur x) =
    unveilsOf X sums u x ((x.verdict u.view.rid).elim 0 fun y => deltaOf x u.req.prog y.1 ((cur y.1.rid).getD w)) := by
  refine congrArg (fun test => (x.shown u.view.rid).elim (given _ test) .pure) (funext fun β => propext ?_)
  refine forall₂_congr fun v ok => ⟨fun h y z e e' => ?_, fun h y z e e' => ?_⟩
  · have := h (((cur v.rid).getD w).mix y.1, y.2) z e (by simp [plugS, e'])
    simpa only [e, Option.elim, deltaOf, e', Option.map_some, Option.getD_some, offset_plug, blinded_plug] using this
  · obtain ⟨y', e₁, rfl⟩ := Option.map_eq_some_iff.1 e'
    have := h y' z e e₁
    simpa only [show x.verdict u.view.rid = _ from e, Option.elim, deltaOf, e₁, Option.map_some, Option.getD_some, offset_plug,
      blinded_plug] using this
theorem behind_plug (i n u) : Behind (plugS w cur x) i n u = Behind x i n u := by simp only [Behind, ne_eq, world_plug]; rfl

theorem tw_done {f o : Prop} {y y' : E.Sim} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} {p'} (c : Tw X M b (Inn b) p p' s t) :
    Tw X M b (Out b) (doneH up₁ ⟨y, f, o⟩ p) (doneH upM ⟨y', f, o⟩ p') s t := by
  refine c.bind ?_
  rintro _ s a t ⟨w, cur, h, fl, rfl⟩
  simp only [fresh, bind_assoc, pure_bind]
  refine (tw_up' .look ⟨fun _ => rfl, nofun⟩ h).bind ?_
  rintro r s _ t ⟨rfl, h⟩
  refine (tw_up' .clash ⟨fun _ => rfl, nofun⟩ h).bind ?_
  rintro q s _ t ⟨rfl, h⟩
  exact .pure ⟨rfl, w, cur, h, fl, rfl⟩
theorem tw_keep (i : G.H) (o : Option (G.View × Option G.Msg)) (P : G.Program) (h : Lo w cur x.base.known s t) :
    Tw X M b (fun a s a' t => a = plugS w cur a' ∧ Lo w cur a'.base.known s t ∧ a'.world = x.world) (keep up₁ i (plugS w cur x) o P) (keep upM i x o P) s t := by
  rcases o with _ | ⟨v, _ | m⟩
  · exact .pure ⟨rfl, h, rfl⟩
  · exact .pure ⟨rfl, h, rfl⟩
  · refine Tw.map (P := Eqv w cur x.base.known) (.ite .rfl (fun _ => .map (P := Eqv w cur x.base.known) ?_ fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
      fun _ => .pure ⟨rfl, h⟩) fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2, rfl⟩
    rw [grow_pure, grow_pure fun z => upM (.hash z)]
    exact tw_via (fun z _ _ h => tw_up' (.hash z) ⟨fun _ => rfl, nofun⟩ h) _ h
theorem tw_redraw (test : G.Table → Prop) (rid : G.Dg) (P : G.Program) (h : Lo w cur x.base.known s t) (fl : Flat b w cur x.world)
    (sp : t.1.2.spoiled rid) (kn : t.1.1.known.isSome) :
    Tw X M b (fun a s a' t => ∃ u, a = u.mix a' ∧ Lo w (update cur rid (some u)) x.base.known s t ∧
      (b = false → ∀ n, (update cur rid (some u) n).getD w = w))
      (redrawOf b test P (plugS w cur x)) (redrawB test rid P x) s t := by
  have lo (u : G.Table) (test') : Lo w (update cur rid (some u)) x.base.known s (t.1, t.2.1, t.2.2.opens (Ty := Ty E) (split G) rid test' u) :=
    ⟨h.real, h.aux, ⟨h.deep.tape, h.deep.tb, h.deep.w, by rw [← h.deep.cur]; rfl⟩, fun n z => by
      by_cases q : n = rid
      exacts [q ▸ sp, h.sp n (by rwa [update_of_ne q] at z)], h.kn, h.known⟩
  unfold Tw
  rw [redrawB, lawWith_map, boxM_law, Cells.box, PMF.map_comp, PMF.map_comp]
  cases b with
  | true =>
    rw [redrawOf, if_pos rfl, if_pos rfl, drawn, lawWith_map, lawWith_sample, PMF.map_comp]
    exact (Twin.refl _).map _ _ fun u _ e => e ▸ ⟨u, rfl, lo u _, nofun⟩
  | false =>
    rw [redrawOf, if_neg nofun, if_neg nofun, truly, lawWith_map, peek₁, lawWith_call, PMF.pure_map]
    simp only [below, Lock.beside, peeked, PMF.pure_map]
    refine .pure ⟨w, ?_, h.deep.w ▸ lo _ _, fun _ n => ?_⟩
    · obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 kn
      simp only [h.real, Real.table, plugR, e, comp_apply, Setting.Sim.table, ← h.known, Option.getD_some]
    · by_cases q : n = rid
      · rw [q, update_self]; rfl
      · rw [update_of_ne q]; exact fl.1 rfl n
theorem tw_spoils (y : G.Request) (rid : G.Dg) (T : G.Track) (h : Lo w cur x.base.known s t) (fl : Flat b w cur x.world) :
    Tw X M b (fun a s a' t => Inn b ((), a) s ((), a') t) (spoilsH X M up₁ (redrawOf b) y rid T (plugS w cur x))
      (spoilsH X M upM (redrawB · rid) y rid T x) s t := by
  refine .ite (not_congr (world_plug rid)) (fun _ => .pure ⟨w, cur, h, fl, rfl⟩) fun z =>
    (tw_up (.spoil y.prog rid) h fun _ _ e => by cases e; exact fl.2 _ (not_not.1 z)).bind ?_
  rintro (_ | ⟨rest, car, priv⟩) s _ t ⟨rfl, h, po⟩
  · exact .pure ⟨w, cur, h, fl, rfl⟩
  refine (tw_redraw _ rid y.prog h fl (po nofun).1 (po nofun).2).bind ?_
  rintro _ s a t ⟨u, rfl, h, fl'⟩
  refine .pure ⟨w, _, h, ⟨fl', fun n e => ?_⟩, ?_⟩
  · by_cases q : n = rid
    · subst q; simp at e
    · rw [update_of_ne q]; exact fl.2 n (by simpa [update_of_ne q] using e)
  simp only [plugS, Prod.mk.injEq, Extra.Sim.mk.injEq, true_and, and_true]
  funext n
  by_cases q : n = rid
  · subst q; simp
  · simp [update_of_ne q]
theorem tw_delta (P : G.Program) (v : G.View) (o : Prop) (h : Lo w cur x.base.known s t) (fl : Flat b w cur x.world) : Tw X M b (Inn b)
    (pure (spoiledGoal X P v (plugS w cur x), plugS w cur x, o)) ((fun Δ => (goalOf X P v x Δ, x, o)) <$> deltaB x P v) s t := by
  rw [goal_plug]
  exact Tw.map (f := fun Δ => (goalOf X P v x Δ, plugS w cur x, o)) (tw_read v.rid {v.rid} .blinds (deltaOf x P v) h)
    fun _ _ _ _ e => ⟨w, cur, e.2, fl, by rw [e.1]⟩
theorem tw_closes (i : G.H) (u : Course G) (h : Lo w cur x.base.known s t) (fl : Flat b w cur x.world) :
    Tw X M b (Inn b) (closesH X M up₁ (redrawOf b) i u (plugS w cur x)) (closesB X M i u x) s t := by
  refine .ite (not_congr (world_plug _)) (fun _ => tw_delta _ _ _ h fl) fun _ => (tw_up' (.track _ _) ⟨fun _ => rfl, nofun⟩ h).bind ?_
  rintro (_ | T) s _ t ⟨rfl, h⟩
  · exact .pure ⟨w, cur, h, fl, rfl⟩
  refine (tw_up' (.probe ..) ⟨fun _ => rfl, nofun⟩ h).bind ?_
  rintro ok s _ t ⟨rfl, h⟩
  refine .ite .rfl (fun _ => .pure ⟨w, cur, h, fl, rfl⟩) fun _ => ?_
  rw [← bind_pure_comp]
  refine (tw_spoils (x := { x with verdict := update x.verdict u.view.rid (some (u.view, ok)) }) _ _ _ h fl).bind ?_
  rintro _ s r t ⟨w, cur, h, fl, ⟨⟩⟩
  exact tw_delta _ _ _ h fl

variable (X M) in
abbrev coreOf (b : Bool) : E.Core (Ask₁ E) (Ans₁ E) (Hy E) := (hyb X M up₁ (redrawOf b)).core X
variable {y y' : Hy E}
theorem tw_fix (a a') (r : Rel b y s y' t) :
    Tw X M b (Out b) (((), ·) <$> (coreOf X M b).fix a a' y) (((), ·) <$> ((coreB X M).core X).fix a a' y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  refine Tw.map (P := Rel b) ((tw_up (.fix a) h nofun).bind fun _ s _ t e => .map (tw_done (.pure ⟨w, cur, e.2.1, fl, rfl⟩)) fun _ _ _ _ e => e.2)
    fun _ _ _ _ e => ⟨rfl, e⟩
theorem tw_plain (c : Plus G) (hc : Still c) (r : Rel b y s y' t) :
    Tw X M b (Out b) (doneH up₁ y ((·, y.sim, False) <$> up₁ c)) (doneH upM y' ((·, y'.sim, False) <$> upM c)) s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  exact tw_done (.map (tw_up' c hc h) fun _ _ _ _ e => ⟨w, cur, e.2, fl, by rw [e.1]⟩)
theorem tw_go (i n) (r : Rel b y s y' t) : Tw X M b (Out b) ((coreOf X M b).go i n y) (((coreB X M).core X).go i n y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  simp only [GoalCore.core, hyb, coreB, show (plugS w cur y'.sim).runs = y'.sim.runs from rfl, show (plugS w cur y'.sim).base = y'.sim.base from rfl]
  cases y'.sim.runs i n with
  | some L =>
    refine tw_done (.map (P := Eqv w cur y'.sim.base.known) ?_ fun _ _ _ _ e => ⟨w, cur, e.2, fl, by rw [e.1]; rfl⟩)
    rw [table_plug, ← fixed_speaks]
    exact tw_owned _ _ h
  | none =>
    refine tw_done ?_
    cases y'.sim.base.runs i n with
    | joining c =>
      refine .ite (not_congr (world_plug _)) (fun _ => .pure ⟨w, cur, h, fl, rfl⟩) fun _ => (tw_up' (.enter i n) ⟨fun _ => rfl, nofun⟩ h).bind ?_
      rintro o s _ t ⟨rfl, h⟩
      exact .map (tw_keep i o _ h) fun _ _ _ _ e => ⟨w, cur, e.2.1, e.2.2 ▸ fl, by rw [e.1]⟩
    | _ => exact .pure ⟨w, cur, h, fl, rfl⟩
theorem tw_reply (i n e) (r : Rel b y s y' t) : Tw X M b (Out b) ((coreOf X M b).reply i n e y) (((coreB X M).core X).reply i n e y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  simp only [GoalCore.core, hyb, coreB, show (plugS w cur y'.sim).runs = y'.sim.runs from rfl, show (plugS w cur y'.sim).base = y'.sim.base from rfl]
  cases y'.sim.runs i n with
  | some L =>
    refine tw_done (.map (P := Eqv w cur y'.sim.base.known) ?_ fun _ _ _ _ e => ⟨w, cur, e.2, fl, by rw [e.1]; rfl⟩)
    rw [table_plug, ← fixed_hears]
    exact tw_owned _ _ h
  | none =>
    refine tw_done ?_
    cases y'.sim.base.runs i n with
    | live c =>
      refine .ite (not_congr (world_plug _)) (fun _ => .pure ⟨w, cur, h, fl, rfl⟩) fun _ => (tw_up' (.hear i n e) ⟨fun _ => rfl, nofun⟩ h).bind ?_
      rintro o s _ t ⟨rfl, h⟩
      exact .map (tw_keep i o _ h) fun _ _ _ _ e => ⟨w, cur, e.2.1, e.2.2 ▸ fl, by rw [e.1]⟩
    | _ => exact .pure ⟨w, cur, h, fl, rfl⟩
theorem tw_entry (m i n c u) (r : Rel b y s y' t) :
    Tw X M b (Out b) ((coreOf X M b).entry m i n c u y) (((coreB X M).core X).entry m i n c u y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  refine Tw.bind (P := Out b) (tw_done (.map (P := Inn b) (.ite .rfl (fun _ => tw_closes i u h fl) fun _ => .pure ⟨w, cur, h, fl, rfl⟩) ?_)) ?_
  · rintro _ s a t ⟨w', cur', h, fl, rfl⟩
    exact ⟨w', cur', h, fl, by rw [behind_plug]⟩
  · rintro a s a' t ⟨e₁, w, cur, h, fl, e₂⟩
    exact (tw_sample _ h).bind fun _ _ _ _ e => .pure ⟨by rw [e.1, e₁], w, cur, e.2, fl, e₂⟩
theorem tw_finish (i n) (r : Rel b y s y' t) :
    Tw X M b (Out b) (((), ·) <$> (coreOf X M b).finish i n y) (((), ·) <$> ((coreB X M).core X).finish i n y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  refine Tw.map (P := Rel b) (.map (tw_done ?_) fun _ _ _ _ e => e.2) fun _ _ _ _ e => ⟨rfl, e⟩
  simp only [show (plugS w cur y'.sim).base = y'.sim.base from rfl]
  cases y'.sim.base.runs i n with
  | live c =>
    exact .ite (and_congr (world_plug _) .rfl) (fun _ => .map (tw_up' (.finish i n) ⟨fun _ => rfl, nofun⟩ h) fun _ _ _ _ e => ⟨w, cur, e.2, fl, rfl⟩)
      fun _ => .pure ⟨w, cur, h, fl, rfl⟩
  | _ => exact .pure ⟨w, cur, h, fl, rfl⟩
theorem tw_shows (m i n u) (r : Rel b y s y' t) :
    Tw X M b (Out b) ((coreOf X M b).shows m i n u y) (((coreB X M).core X).shows m i n u y') s t := by
  obtain ⟨w, cur, h, fl, rfl⟩ := r
  refine tw_done (Tw.bind (P := fun a s a' t => Inn b ((), a) s ((), a') t) ((tw_up' (.track _ _) ⟨fun _ => rfl, nofun⟩ h).bind ?_) ?_)
  · rintro (_ | T) s _ t ⟨rfl, h⟩
    · exact .pure ⟨w, cur, h, fl, by rw [propext (world_plug _)]⟩
    · exact tw_spoils _ _ _ h fl
  rintro _ s ⟨x, o⟩ t ⟨w, cur, h, fl, ⟨⟩⟩
  dsimp only at h ⊢
  rw [unveils_plug, ← bind_pure_comp, ← pure_bind (f := fun Δ => sample (unveilsOf X _ u x Δ) >>= _)]
  refine Tw.bind (P := Eqv w cur x.base.known) ?_ ?_
  · cases x.verdict u.view.rid with
    | none => exact .pure ⟨rfl, h⟩
    | some v => exact tw_read _ _ .blinds (deltaOf x u.req.prog v.1) h
  rintro Δ s _ t ⟨rfl, h⟩
  refine (tw_sample _ h).bind ?_
  rintro β s _ t ⟨rfl, h⟩
  rw [← pure_bind (f := fun a => pure (a, (shownH m.runs i n u (plugS w cur x, o) β).2)) (x := (shownH m.runs i n u (plugS w cur x, o) β).1)]
  refine Tw.bind (P := Eqv w cur x.base.known) ?_ fun _ _ _ _ e => .pure ⟨w, cur, e.2, fl, by rw [e.1]; simp only [shownH, behind_plug]; rfl⟩
  simp only [shownH, show (plugS w cur x).runs = x.runs from rfl, table_plug]
  cases x.runs i n with
  | none => exact .pure ⟨rfl, h⟩
  | some L =>
    exact Tw.map (f := some) (tw_read u.view.rid {L.view.rid} .opened (fun t => opened L (tableB x u.req.prog u.view.rid t)
      (Setting.pick β (x.bare.2 u.view.rid)) i) h) fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩

end RobustTools.Proof.Batch.Boxed
