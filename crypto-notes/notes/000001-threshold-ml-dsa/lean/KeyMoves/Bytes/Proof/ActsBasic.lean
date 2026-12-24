import KeyMoves.Bytes.Proof.BasicSame

/-! # Bytes and symbols: births, genesis, the chain, tasks and keys that are shown -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
set_option linter.unusedVariables false
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem step_enter (p K j) : X.StepOk C i (.enter p K j) := .quiet rfl rfl fun k u s s' tr b₀ ev base _ => by
  have l := base.rel.place p
  simp only [step, enter, KeyMoves.step, KeyMoves.enter, Book.act, val_bind, val_guard, val_pure]
  refine (Sim.guard ?_).bind fun v _ _ _ n g => .pure ⟨rfl, rfl, (base.rel.put ?_).up n.fine n.le, rfl, rfl⟩
  · rw [l.seat, X.G.com_admissible, Option.isNone_map]
    simp only [Scene.D_named, decide_eq_false_iff_not, not_le]
    exact and_congr_right fun h => by rw [X.G.line_iff h]; rfl
  · have none' (n) : (s'.place p).setups n = none := by
      rcases e : (s'.place p).setups n with _ | y
      · rfl
      · obtain ⟨_, a, -⟩ := base.trace.setup_held X.G.H_inj (.head _) e
        simpa [a] using g.2.2.1
    refine { l with seat := rfl, setups := ⟨fun d n e => ?_, l.setups.left, l.setups.right⟩ }
    have := l.setups.rel d n e
    rw [none'] at this ⊢
    generalize (s.place p).setups d = z at this
    cases this; exact .none
theorem kid_gives {X : Case F} {S} [Easy S] {u : Store F} {y y' : Birth (On T)} (h : X.Stays u.book (·.birth X.G y) y') (g : ℕ) :
    X.Gives S u (kid y g) (X.dig (y'.kid X.G.D g)) (X.Name · (X.dig (y'.kid X.G.D g)) (y'.kid X.G.D g)) := .intro fun w f => by
  obtain ⟨a, c, d, -, -, e, e'⟩ := birth_fields h f
  simp only [kid, Birth.kid, a, c, d, Scene.D_H, dig_H]
  exact (suOf_gives e e').bind fun v n q => (hash_gives fun b l g => by simp only [Book.word, q b l g]).mono fun v' n' q' => stays_name q' n'.wf.fit
theorem point_eq {X : Case F} {b} {y y' : Birth (On T)} (h : X.Stays b (·.birth X.G y) y') (f : X.Fine b) (key j) :
    y'.point X.G.D (X.G.picks C) key j = y.point F.design C key j := by
  obtain ⟨a, c, d, e, e', -⟩ := birth_fields h f
  simp only [Birth.point, a, c, d, e, e', Scene.picks_plus, Scene.picks_star]; rfl
theorem step_keepFirst (p g) : X.StepOk C i (.keepFirst p g) := .quiet rfl rfl fun k u s s' tr b₀ ev base _ => by
  have l := base.rel.place p
  simp only [step, keepFirst, KeyMoves.step, KeyMoves.keepFirst, Book.act, val_bind, val_guard, val_pure, val_some?]
  refine (seat_sim base.rel).bind fun u₁ ⟨K, j⟩ _ _ n₁ q => ?_
  obtain ⟨rfl, -⟩ := q
  refine (Sim.need (base.rel.births g)).bind fun u₂ y y' _ n₂ q => ?_
  have le₁ := n₁.le; have le₂ := n₂.le
  obtain ⟨a, c, d, e, -, e₁, e₂⟩ := birth_fields q base.fine
  refine .given (suOf_gives e₁.up e₂.up) fun u₃ n₃ su => ?_
  have le₃ := n₃.le
  have held := (l.up n₃.fine).setups.rel _ _ su
  refine (Sim.guard ?_).bind fun u₄ _ _ _ n₄ _ => ?_
  · rw [rel_isNone l.gen, a, c, d, e, X.G.com_inj.eq_iff, Scene.com_all]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun _ => ?_
    generalize (s.place p).setups _ = z, (s'.place p).setups _ = z' at held
    cases held with
    | none => simp
    | some r => simp [r.admitted]
  have le₄ := n₄.le
  refine .given (kid_gives q.up g) fun u₅ n₅ name => ?_
  have le₅ := n₅.le
  have l₅ := l.up n₅.fine
  exact .pure ⟨rfl, rfl, (base.rel.up n₅.fine).put { l₅ with firsts := l₅.firsts.update n₅.fine name (.some (by rw [point_eq C q base.fine])) }, rfl, rfl⟩
theorem step_badPoint (p g j) : X.StepOk C i (.badPoint p g j) := .quiet rfl rfl fun k u s s' tr b₀ ev base _ => by
  simp only [step, badPoint, KeyMoves.step, KeyMoves.badPoint, Book.act, val_bind, val_guard, val_pure, val_some?]
  refine (Sim.need (base.rel.births g)).bind fun u₁ y y' _ n₁ q => ?_
  have le₁ := n₁.le
  refine .given (kid_gives q.up g) fun u₂ n₂ name => ?_
  have le₂ := n₂.le
  refine (Sim.guard ?_).bind fun u₃ _ _ _ n₃ _ => ?_
  · rw [rel_isSome (((base.rel.place p).up n₂.fine).firsts.rel _ _ name), (birth_fields q base.fine).1, Scene.com_bad]
  · have le₃ := n₃.le
    exact .pure ⟨by rw [point_eq C q base.fine], rfl, base.rel.up n₃.fine, rfl, rfl⟩
theorem sound_iff {X : Case F} {b s s'} (h : X.Rel b s s') (K j) : Bytes.Sound X.G.P s F K j ↔ KeyMoves.Sound X.G.D s' (X.G.com K) j := by
  have seat (p) : (∀ y ∈ (s.place p).seat, y = (K, j)) ↔ ∀ y ∈ (s'.place p).seat, y = (X.G.com K, j) := by
    rw [(h.place p).seat]
    rcases (s.place p).seat with _ | ⟨K', j'⟩ <;> simp [X.G.com_inj.eq_iff]
  constructor
  · rintro ⟨q, o, a, c, d⟩
    exact ⟨_, X.G.owner_iff.1 o, rfl, by simp, a, (seat q).1 c, h.lost ▸ d⟩
  · rintro ⟨⟨q, q'⟩, o, e, n, a, c, d⟩
    cases e
    exact ⟨⟨q, by simpa using n⟩, X.G.owner_iff.2 o, a, (seat q).2 c, h.lost ▸ d⟩
theorem step_publish (σ G) : X.StepOk C i (.publish σ G) := .quiet rfl rfl fun k u s s' tr b₀ ev base kept => by
  have e := kept.genesis
  obtain ⟨key, -, first, kid⟩ := genesis_fields e base.fine
  simp only [step, publish, KeyMoves.step, KeyMoves.publish, Book.act, val_bind, val_guard, val_pure]
  refine (Sim.guard ?_).bind fun v _ _ _ n g => .pure ⟨rfl, rfl, Rel.up { base.rel with gens := rel_update base.rel.gens (.some e) } n.fine n.le, rfl, rfl⟩
  rw [rel_isNone (base.rel.gens σ), first, key, Scene.com_all]
  refine and_congr_right fun _ => forall₂_congr fun j _ => ?_
  rw [← sound_iff base.rel]
  refine imp_congr_right fun ⟨q, o, _⟩ => ?_
  simp only [Option.mem_def, show owner X.G.P F G.first j = some q from o, X.G.owner_iff.1 o, Option.some.injEq, exists_eq_left',
    rel_eq ((base.rel.place q).firsts.rel _ _ kid)]
theorem step_sign (p n d) : X.StepOk C i (.sign p n d) := .untested rfl fun k u u₁ s s' tr b₀ ev st base le _ => ⟨fun _ _ => False, by
  rw [if_pos (show ¬ Tr.Capped s'.veil (b₀.act X.G s'.veil (.sign p n d)) from id)]
  simp only [step, KeyMoves.step, Book.act, val_bind, val_pure]
  refine .bind (seat_sim base.rel) fun u₂ ⟨K, j⟩ _ _ n₂ q => ?_
  obtain ⟨rfl, -⟩ := q
  have le₂ := n₂.le
  have e : X.Word u₂.book (.claim K j (.other n) d) (.claim (X.G.com K) j (.other n) (b₀.name X.G d)) := fun b l g => by
    simp only [Book.word, st.kept.name b (by order) g]
  exact .of ((sign_ends e).then fun v a w f gr q => .tags rfl base w f (le₂.trans gr.le) rfl ((base.rel.up f (le₂.trans gr.le)).logs _) rfl (t := [])
    (List.append_nil _).symm nofun (l := [(p, _)]) rfl (fun z m => by cases List.mem_singleton.1 m; exact ⟨_, rfl, q.2⟩) (n₂.signed ▸ congrArg (·.2) q.1)
    (n₂.signed ▸ congrArg (·.1) q.1))⟩
theorem step_takeTask (p n t) : X.StepOk C i (.takeTask p n t) := .quiet rfl rfl fun k u s s' tr b₀ ev base _ => by
  simp only [step, takeTask, KeyMoves.step, KeyMoves.takeTask, Book.act, val_bind]
  refine (run_sim base.rel base.fine).bind fun u₁ r r' _ n₁ q => ?_
  obtain ⟨live, step⟩ := q
  have fl := live.rel.fields base.fine
  have iv := fl.invite _ le_rfl base.fine
  have le₁ := n₁.le
  have sets : (X.G.task t).sets = t.sets := by cases t <;> rfl
  have rest {v : Store F} (le : u.book ≤ v.book) : X.Sim (X.Calm s' tr) v (do
      guard (r.me ∈ roles t.sets.1 t.sets.2 ∧ ∀ l ∈ roles t.sets.1 t.sets.2,
        l ∈ r.list.map Prod.fst ∧ l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened)
      let rid ← hash (.rid t (← hash (.heard r.invite r.list)))
      pure ([], [], s.putRun p n (some { r with step := 2, task := some t, rid, th := rid })))
      (val X.t (do
        guard (r'.me ∈ roles (X.G.task t).sets.1 (X.G.task t).sets.2 ∧ ∀ l ∈ roles (X.G.task t).sets.1 (X.G.task t).sets.2,
          l ∈ r'.list.map Prod.fst ∧ l ∉ r'.disputed ∧ (r'.invite.side l.new, l.index) ∉ r'.opened)
        let rid := X.G.D.H (.rid (X.G.task t) (X.G.D.H (.heard r'.invite r'.list)))
        pure ([], s'.putRun p n (some { r' with step := 2, task := some (X.G.task t), rid, th := rid })))) (X.Quiet s') := by
    simp only [val_bind, val_guard, val_pure]
    refine (Sim.guard ?_).bind fun u₂ _ _ _ n₂ _ => ?_
    · have list : r'.list.map Prod.fst = r.list.map Prod.fst := by rw [← fl.list _ le_rfl base.fine]; simp [Book.heard]
      have opened (K j) : (X.G.com K, j) ∈ r'.opened ↔ (K, j) ∈ r.opened := by
        rw [fl.opened]; exact List.mem_map_of_injective (f := fun y : Com (On T) × ℕ => (X.G.com y.1, y.2)) (a := (K, j))
          fun a c e => Prod.ext (X.G.com_inj (congrArg (·.1) e)) (congrArg (·.2) e)
      simp only [sets, fl.me, list, fl.disputed, fl.side, opened]
    have le₂ := n₂.le
    refine .given (hash_gives (w' := .heard r'.invite r'.list) fun b l g => by simp only [Book.word, fl.invite b (by order) g, fl.list b (by order) g])
      fun u₃ n₃ h₃ => ?_
    have le₃ := n₃.le
    refine .given (hash_gives (w' := .rid (X.G.task t) (X.G.H (.heard r'.invite r'.list))) fun b l g => by simp only [Book.word, stays_name h₃ n₃.wf.fit b l g])
      fun u₄ n₄ h₄ => ?_
    have le₄ := n₄.le
    refine .pure ⟨rfl, rfl, (base.rel.up n₄.fine).putRun (.some ⟨fun b l g => ?_, fun _ _ _ _ => nofun, live.rel.out⟩), rfl, rfl⟩
    have e := live.rel.all b (by order) g
    have e' := stays_name h₄ n₄.wf.fit b l g
    cases r; cases r'
    simp only [Book.run, KeyMoves.Run.mk.injEq] at e e' ⊢
    simp_all
  rcases e : r.invite with ⟨K, kind, I⟩ | ⟨old, S, R, new, S', ticket⟩ <;> rw [e] at iv <;> rw [← iv] <;> rcases t with ⟨K', kind', L⟩ | ⟨Z, Z', key, profile⟩ <;>
    simp only [Book.invite, Scene.task, val_bind, val_guard, val_failure, val_some?]
  · exact (Sim.guard (by rw [X.G.com_inj.eq_iff, Scene.com_forest, X.G.com_fits])).bind fun u₂ _ _ _ n₂ _ => by
      have := rest (le₁.trans n₂.le); rw [e, ← iv] at this; simp only [val_bind] at this; exact this
  · exact Ends.failure
  · exact Ends.failure
  · refine (Sim.need (base.rel.place p).gen).bind fun u₂ G G' _ n₂ q => ?_
    obtain ⟨a, c, -⟩ := genesis_fields q base.fine
    exact (Sim.guard (by rw [a, c, Scene.com_threshold, Scene.com_threshold])).bind fun u₃ _ _ _ n₃ _ => by
      have := rest ((le₁.trans n₂.le).trans n₃.le); rw [e, ← iv] at this; simp only [val_bind] at this; exact this
theorem own_keys {X : Case F} {b : Book F} {a a' : Leaf (On T)} (h : X.Stays b (·.own X.G a) a') : X.Key b a.half a'.half ∧ X.Key b a.tagKey a'.tagKey :=
  ⟨fun c l g => congrArg (·.half) (h c l g), fun c l g => congrArg (·.tagKey) (h c l g)⟩
theorem forall₂_filterMap {α β A : Type} {R : α → β → Prop} {f : A → Option α} {g : A → Option β} (h : ∀ a, Option.Rel R (f a) (g a)) (l : List A) :
    List.Forall₂ R (l.filterMap f) (l.filterMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have := h a
    simp only [List.filterMap_cons]
    generalize f a = x, g a = y at this
    cases this with
    | none => exact ih
    | some r => exact .cons r ih
theorem step_disclose (p n) : X.StepOk C i (.disclose p n) := .untested rfl fun k u₀ u s s' tr b₀ ev st base _ _ => ⟨fun _ _ => False, .of <| by
  rw [if_pos (show ¬ Tr.Capped s'.veil (b₀.act X.G s'.veil (.disclose p n)) from id)]
  simp only [step, disclose, KeyMoves.step, KeyMoves.disclose, Book.act, val_bind, val_guard, val_pure, val_some?]
  refine Sim.ends (R := fun v a c => X.Post C i u s' tr (.disclose p n) (fun _ _ => False) v a c) ?_ fun _ _ _ _ _ q => q
  refine (seat_sim base.rel).bind fun u₁ ⟨K, j⟩ _ _ n₁ q => ?_
  obtain ⟨rfl, -⟩ := q
  refine (Sim.need ((base.rel.place p).runs n)).bind fun u₂ r r' _ n₂ q => ?_
  have fl := q.fields base.fine
  refine (Sim.guard (by rw [fl.step])).bind fun u₃ _ _ _ n₃ g => ?_
  have n' := (n₁.trans n₂).trans n₃
  have rest {v early early'} (n₄ : X.Next (X.Calm s' tr) u v) (h : List.Forall₂ (X.Key v.book) early early') : X.Post C i u s' tr (.disclose p n) (fun _ _ => False) v
      ([], (early ++ (roles r.sets.1 r.sets.2).filterMap fun l => (r.out l).map (·.half)).map bits, quit s p n r)
      ([], s'.quit p n r' (early' ++ (roles r'.sets.1 r'.sets.2).filterMap fun l => (r'.out l).map (·.half))) := by
    have z := (base.rel.up n₄.fine n₄.le).putRun (p := p) (n := n) .none
    refine .shown rfl base n₄ rfl { z with } rfl rfl (List.rel_append h ?_) rfl
    rw [fl.sets]
    refine forall₂_filterMap (fun l => ?_) _
    have := fl.out l
    generalize r.out l = x, r'.out l = y at this
    cases this with
    | none => exact .none
    | some a => exact .some ((own_keys a).1.up n₄.le)
  have iv := fl.invite _ le_rfl base.fine
  rcases e : r.invite with _ | _ <;> rw [e] at iv <;> rw [← iv] <;> simp only [Book.invite, fl.me]
  · exact .given (.pure (Q := fun _ => True) trivial) fun v n₄ _ => .pure (rest (n'.trans n₄) .nil)
  by_cases c : r.me.new = true <;> simp only [c, if_true, if_false, Bool.false_eq_true]
  · refine .given (Gives.mapM (fun _ => .has _) fun v n₄ l _ => saltOf_gives ((fl.rid g.1.1).up (n'.le.trans n₄.le))) fun v n₄ h => .pure (rest (n'.trans n₄) ?_)
    rw [Scene.com_all, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun l m => key_of (h l m) n₄.wf.fit
  · exact .given (seed_gives.map _) fun v n₄ h => .pure (rest (n'.trans n₄) (.cons (key_of h n₄.wf.fit) .nil))⟩
theorem step_complain (p n l) : X.StepOk C i (.complain p n l) := .untested rfl fun k u₀ u s s' tr b₀ ev st base _ _ => ⟨fun _ _ => False, .of <| by
  rw [if_pos (show ¬ Tr.Capped s'.veil (b₀.act X.G s'.veil (.complain p n l)) from id)]
  simp only [step, complain, KeyMoves.step, KeyMoves.complain, Book.act, val_bind, val_guard, val_some?]
  refine Sim.ends (R := fun v a c => X.Post C i u s' tr (.complain p n l) (fun _ _ => False) v a c) ?_ fun _ _ _ _ _ q => q
  refine (seat_sim base.rel).bind fun u₁ _ _ _ n₁ _ => (Sim.need ((base.rel.place p).runs n)).bind fun u₂ r r' _ n₂ q => ?_
  have fl := q.fields base.fine
  refine (Sim.need (fl.out l)).bind fun u₃ a a' _ n₃ o => (Sim.guard (by rw [fl.me, fl.sets])).bind fun u₄ _ _ _ n₄ _ => ?_
  have n' := ((n₁.trans n₂).trans n₃).trans n₄
  have rest {v} (n₅ : X.Next (X.Calm s' tr) u v) : X.Post C i u s' tr (.complain p n l) (fun _ _ => False) v ([], [bits a.tagKey], quit s p n r)
      ([], s'.quit p n r' [a'.tagKey]) := by
    have z := (base.rel.up n₅.fine n₅.le).putRun (p := p) (n := n) .none
    exact .shown rfl base n₅ rfl { z with } rfl rfl (.cons ((own_keys o).2.up n₅.le) .nil) rfl
  have iv := fl.invite _ le_rfl base.fine
  rcases e : r.invite with _ | _ <;> rw [e] at iv <;> rw [← iv] <;> simp only [Book.invite, val_bind, val_guard, val_pure] <;>
    exact (Sim.guard (by rw [fl.step])).bind fun v _ _ _ n₅ _ => .pure (rest (n'.trans n₅))⟩
/-- The members of the family of a set-up that a place holds are nodes. -/
theorem family_nodes {D : Design (On T)} {C k} {s : State (On T)} {tr p su x} (hH : Injective D.H) (h : Trace D C k (s :: tr)) (e : (s.place p).setups su = some x) :
    ∀ U ∈ (D.forest x.K x.kind x.L).family, U ∈ (D.forest x.K x.kind x.L).nodes := by
  obtain ⟨j, -, a⟩ := h.setup_held hH (.head _) e
  obtain ⟨q, n, r, list, t⟩ := h.took a
  obtain ⟨I, iv⟩ := t.invite
  have : x.L = r.sets.1 := congrArg (·.L) t.form
  exact this ▸ ((h.fine t.was).sets (by rw [t.step]; omega) iv).fits.2.2.2.2.2.1
theorem step_showSeed (p d U) : X.StepOk C i (.showSeed p d U) := .untested rfl fun k u₀ u s s' tr b₀ ev st base le _ => ⟨fun _ _ => False, .of <| by
  rw [if_pos (show ¬ Tr.Capped s'.veil (b₀.act X.G s'.veil (.showSeed p d U)) from id)]
  simp only [step, KeyMoves.step, Book.act, val_bind, val_guard, val_pure]
  refine Sim.ends (R := fun v a c => X.Post C i u s' tr (.showSeed p (b₀.name X.G d) U) (fun _ _ => False) v a c) ?_ fun _ _ _ _ _ q => q
  refine (seedAt_sim base.rel base.fine (st.kept.name.up le)).bind fun u₁ ⟨x, y⟩ ⟨x', y'⟩ _ n₁ q => ?_
  dsimp only at q
  obtain ⟨K, j, -, -, held, r, -, rfl, fam, out⟩ := q
  refine (Sim.guard (by rw [r.K, r.L, Scene.com_bad])).bind fun v _ _ _ n₂ _ => .pure ?_
  have n' := n₁.trans n₂
  have node := family_nodes X.G.H_inj base.trace held U
  rw [r.K, r.kind, r.L, Scene.com_forest] at node
  exact .shown rfl base n' rfl ((base.rel.up n'.fine n'.le).logs _) rfl rfl (.cons ((r.node U (node fam) out).up n'.le) .nil) rfl⟩

end KeyMoves.Bytes
