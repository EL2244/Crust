import RobustTools.Proof.BatchToStrictActs
/-! The order of acts and the caller run alike until a mark is set. -/
noncomputable section
namespace RobustTools.Proof.Batch.Strict
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting Extra
open Committing (State)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {E : Extra G} {τ : Type} {X : G.Profile} {k : GoalCore E (Ask₁ E) (Ans₁ E) τ} {bad : τ → Prop}

variable (k bad) in
/-- The mark stays, a second frame sets it, and goals have subgroups that are zero or large. -/
structure Marked : Prop where
  fix : ∀ a b x, bad x → Leaves bad (k.fix a b x)
  draw : ∀ i x, bad x → Leaves (fun r => bad r.2) (k.draw i x)
  start : ∀ i a b x, bad x → Leaves (fun r => bad r.2) (k.start i a b x)
  go : ∀ i n x, bad x → Leaves (fun r => bad r.2) (k.go i n x)
  reply : ∀ i n e x, bad x → Leaves (fun r => bad r.2) (k.reply i n e x)
  goal : ∀ r (l s : Prop) i n c u x, bad x ∨ s → Leaves (fun r => bad r.2) (k.goal r l s i n c u x)
  finish : ∀ i n x, bad x → Leaves bad (k.finish i n x)
  shows : ∀ r s i n u x, bad x → Leaves (fun r => bad r.2) (k.shows r s i n u x)
  ok : ∀ r l s i n c u x, Leaves (fun r => r.1.Ok) (k.goal r l s i n c u x)

abbrev Side (E : Extra G) (τ : Type) := Shade E τ × E.commits.State × E.locks.State
/-- A program of the caller, with its calls served. -/
def served {α : Type} (a b : Prop) (p : Code E (α × Shade E τ)) (s : E.commits.State × E.locks.State) :
    Prog (Ask₁ E) (Ans₁ E) (α × Side E τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (inner a b) s
abbrev Alike {α : Type} (bad : τ → Prop) (p : Prog (Ask₁ E) (Ans₁ E) (α × E.Mem × τ)) (p' : Prog (Ask₁ E) (Ans₁ E) (α × Side E τ)) : Prop :=
  Like (fun r => bad r.2.2) (fun r => bad r.2.1.x) (fun r r' => r.1 = r'.1 ∧ r'.2 = shade r.2) p p'

theorem commits_stay (hk : Marked k bad) (m : E.Mem) (i n c u x) (h : bad x ∨ (m.tally.Open (tag c u.view) i (frame X c u.req.prog u.view) ∧
    m.tally.Split (tag c u.view) (frame X c u.req.prog u.view))) :
    Leaves (fun r => bad r.2.2) (commits' X hash₁ (k.core X) m i n c u x) := by
  simp only [commits', GoalCore.core]
  split_ifs with o
  · refine ends_bind (P := fun r : (E.tallies.Entry × Prop) × τ => bad r.2) (ends_bind (hk.goal _ _ _ _ _ _ _ _ (h.imp id (·.2))) fun y hy => ends_then _ fun _ => hy)
      fun y hy => ends_then _ fun _ => hy
  · exact h.resolve_right fun c => o c.1
theorem commitsC_stay (hk : Marked k bad) (s : Shade E τ) (i n c u) (h : bad s.x ∨
    ((ghost s.frames).Open (tag c u.view) i (frame X c u.req.prog u.view) ∧ (ghost s.frames).Split (tag c u.view) (frame X c u.req.prog u.view))) :
    Leaves (fun r => bad r.2.x) (commitsC X k s i n c u) := by
  simp only [commitsC]
  split_ifs with o
  · exact ends_bind (ends_via (hk.goal _ _ _ _ _ _ _ _ (h.imp id (·.2))) _) fun y hy => ends_then _ fun _ => hy
  · exact h.resolve_right fun c => o c.1

theorem Like.after' {Q α β β' : Type} {R : Q → Type} {B : β → Prop} {B' : β' → Prop} {Rel : β → β' → Prop} {P : α → Prop} {p p' : Prog Q R α}
    (hp : Leaves P p) (e : p' = p) {f : α → Prog Q R β} {f' : α → Prog Q R β'} (h : ∀ a, P a → Like B B' Rel (f a) (f' a)) :
    Like B B' Rel (p >>= f) (p' >>= f') := e ▸ .after hp h

theorem commits_like (hk : Marked k bad) (b : Prop) (m : E.Mem) (i n c u x) :
    Alike bad (commits' X hash₁ (k.core X) m i n c u x) (served b b (commitsC X k (shade (m, x)).1 i n c u) (m.tally, m.locks)) := by
  by_cases sp : m.tally.Open (tag c u.view) i (frame X c u.req.prog u.view) ∧ m.tally.Split (tag c u.view) (frame X c u.req.prog u.view)
  · refine .bad (commits_stay hk m i n c u x (.inr sp)) (ends_map (ends_serve (commitsC_stay hk _ i n c u (.inr ?_)) _ _) fun _ h => h)
    simpa only [shade, ghost_open, ghost_split] using sp
  simp only [commits', commitsC, GoalCore.core, served, shade, ghost_open, ghost_others, ghost_split]
  split_ifs with o
  · have ns : ¬ m.tally.Split (tag c u.view) (frame X c u.req.prog u.view) := fun s => sp ⟨o, s⟩
    simp only [serve_seq, down_inner, bind_assoc, bind_map_left, map_bind, pure_bind, serve_pure, map_pure, tally, serve_call, inner]
    refine .after (hk.ok _ _ _ _ _ _ _ _) fun y ok => ?_
    simp only [Committing.steps]
    rw [if_pos ⟨o, ns, ok⟩]
    simp only [State.draw, via_bind, via_sample, bind_assoc]
    refine .seq _ fun d => ?_
    refine Like.after' (ends_via (frames_commit (E := E) _) _) (by congr!) fun r hr => ?_
    refine .ret ⟨rfl, ?_⟩
    simp only [shade, hr, Mem.put, Shade.put]
    rfl
  · exact .ret ⟨rfl, rfl⟩

theorem Like.map {α β : Type} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Mem × τ)} {p' : Code E (α × Shade E τ)} {a b s}
    (h : Alike bad p (served a b p' s)) (f : α → β) :
    Alike bad ((fun r => (f r.1, r.2)) <$> p) (served a b ((fun r => (f r.1, r.2)) <$> p') s) := by
  have e : served a b ((fun r => (f r.1, r.2)) <$> p') s = (fun r => (f r.1, r.2)) <$> served a b p' s := by
    simp only [served, serve_map, Functor.map_map]
  rw [e]
  generalize served a b p' s = q at h
  induction h with
  | ret r => exact .ret ⟨congrArg f r.1, r.2⟩
  | bad a b => exact .bad (ends_map a fun _ h => h) (ends_map b fun _ h => h)
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih

theorem like_map {α β : Type} (p : Prog (Ask₁ E) (Ans₁ E) α) {f : α → β × E.Mem × τ} {f' : α → β × Side E τ}
    (h : ∀ a, (f a).1 = (f' a).1 ∧ (f' a).2 = shade (f a).2) : Alike bad (f <$> p) (f' <$> p) := .seq p fun a => .ret (h a)

theorem front_like (hk : Marked k bad) (b : Prop) (c : E.Call) (s : E.Mem × τ) :
    Alike bad (Extra.front X (fun z => up₁ (.hash z)) hash₁ (k.core X) b c s) (served b b (acts X k c (shade s).1) (shade s).2) := by
  obtain ⟨m, x⟩ := s
  rcases c with (z | z) | ask
  · simp only [Extra.front, acts, served, serve_map, down_inner, Functor.map_map]
    exact like_map _ fun _ => ⟨rfl, rfl⟩
  · simp only [Extra.front, acts, served, serve_map, down_inner, Functor.map_map]
    exact like_map _ fun _ => ⟨rfl, rfl⟩
  have run {i n} {f : Course G → Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × τ)} {f' : Course G → Code E (E.Answer × Shade E τ)} (h : ∀ u, Alike bad (f u) (served b b (f' u) (m.tally, m.locks))) :
      Alike bad ((m.runs i n).elim (pure (Answer.refused, m, x)) f)
        (served b b ((m.runs i n).elim (pure (Answer.refused, (shade (m, x)).1)) f') (m.tally, m.locks)) := by
    cases m.runs i n
    · exact .ret ⟨rfl, rfl⟩
    · exact h _
  have ite {p : Prop} [Decidable p] {f : Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × τ)} {f' : Code E (E.Answer × Shade E τ)} (h : Alike bad f (served b b f' (m.tally, m.locks))) :
      Alike bad (if p then f else pure (Answer.refused, m, x))
        (served b b (if p then f' else pure (Answer.refused, (shade (m, x)).1)) (m.tally, m.locks)) := by
    split_ifs
    · exact h
    · exact .ret ⟨rfl, rfl⟩
  cases ask with
  | fix | draw | result =>
    simp only [Extra.front, acts, served, serve_map, down_inner, Functor.map_map]
    exact like_map _ fun _ => ⟨rfl, rfl⟩
  | start i name priv =>
    simp only [Extra.front, acts, served, serve_seq, down_inner, map_bind, bind_map_left]
    refine .seq _ fun ⟨o, y⟩ => ?_
    rcases o with _ | ⟨n, r, rid⟩
    · exact .ret ⟨rfl, rfl⟩
    · exact Like.map (commits_like hk b m i n false _ y) _
  | root i n ρ =>
    refine run fun u => ite ?_
    simp only [served, serve_map, tally, serve_call, inner, Committing.steps, via_pure, map_pure]
    exact .ret ⟨rfl, by simp only [shade, frames_reveal]⟩
  | list i n l =>
    refine run fun u => ite ?_
    simp only [served, serve_seq, tally, serve_call, inner, Committing.steps, map_bind, bind_map_left]
    refine .after (ends_via (frames_test b l) _) fun r hr => ?_
    split_ifs
    · exact .ret ⟨rfl, by simp only [shade, hr]⟩
    · exact .ret ⟨rfl, by simp only [shade, hr, Mem.put, Shade.put]⟩
    · exact .ret ⟨rfl, by simp only [shade, hr, Mem.put, Shade.put]⟩
    · simp only [latches, latch, serve_map, serve_call, inner, Locking.steps, via_pure, map_pure]
      exact .ret ⟨rfl, by simp only [shade, hr, Mem.put, Shade.put]; rfl⟩
    · simp only [latches, latch, serve_seq, serve_call, inner, down_inner, map_bind, bind_map_left, serve_pure, map_pure]
      refine .after (ends_via notes_note _) fun h hh => .seq _ fun y => .ret ⟨rfl, ?_⟩
      simp only [shade, hr, hh, Mem.put, Shade.put]
  | reply i n e =>
    refine run fun u => ite ?_
    dsimp only
    rw [show (shade (m, x)).1.notes (u.view.rid, true) i = (m.locks.noted (u.view.rid, true) i).map (·.2) from rfl]
    split_ifs
    any_goals exact .ret ⟨rfl, rfl⟩
    all_goals
      simp only [served, serve_seq, down_inner, map_bind, bind_map_left]
      refine .seq _ fun ⟨o, y⟩ => ?_
      rcases o with _ | ⟨v, _ | w⟩
      · exact .ret ⟨rfl, rfl⟩
      · exact Like.map (commits_like hk b m i n true _ y) _
      · exact .ret ⟨rfl, rfl⟩
  | ready i n pre =>
    refine run fun u => ite ?_
    simp only [served, latches, latch, serve_seq, serve_call, inner, map_bind, bind_map_left]
    refine .after (ends_via locks_test _) fun r hr => ?_
    split_ifs
    · simp only [serve_map, down_inner, Functor.map_map]
      exact like_map _ fun _ => ⟨rfl, by simp only [shade, hr, Mem.put, Shade.put]⟩
    · exact .ret ⟨rfl, by simp only [shade, hr]⟩
  | «open» i n =>
    refine run fun u => ite ?_
    simp only [served, serve_seq, tally, serve_call, inner, Committing.steps, via_pure, map_pure, pure_bind, serve_map, down_inner,
      Functor.map_map]
    exact like_map _ fun _ => ⟨rfl, Prod.ext rfl (Prod.ext (by simp only [shade]; congr!) rfl)⟩
  | pads i n r => exact run fun u => ite (.ret ⟨rfl, rfl⟩)
  | entry i n =>
    refine run fun u => ite ?_
    simp only [served, serve_map, tally, serve_call, inner, Committing.steps, via_pure, map_pure]
    exact .ret ⟨rfl, by simp only [shade, frames_give]⟩

theorem front_stay (hk : Marked k bad) (b : Prop) (c : E.Call) (s : E.Mem × τ) (h : bad s.2) :
    Leaves (fun r => bad r.2.2) (Extra.front X (fun z => up₁ (.hash z)) hash₁ (k.core X) b c s) := by
  obtain ⟨m, x⟩ := s
  rcases c with (z | z) | ask
  · exact ends_any _ fun _ => h
  · exact ends_any _ fun _ => h
  have run {i n} {f : Course G → Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × τ)} (hf : ∀ u, Leaves (fun r => bad r.2.2) (f u)) :
      Leaves (fun r => bad r.2.2) ((m.runs i n).elim (pure (Answer.refused, m, x)) f) := by
    cases m.runs i n
    · exact h
    · exact hf _
  cases ask with
  | fix => exact ends_map (hk.fix _ _ _ h) fun _ h => h
  | draw => exact ends_map (hk.draw _ _ h) fun _ h => h
  | result => exact ends_any _ fun _ => h
  | start i name priv =>
    refine ends_bind (hk.start _ _ _ _ h) fun ⟨o, y⟩ hy => ?_
    rcases o with _ | ⟨n, r, rid⟩
    · exact hy
    · exact ends_map (commits_stay hk _ _ _ _ _ _ (.inl hy)) fun _ h => h
  | root | pads | entry => exact run fun u => ends_ite h h
  | list =>
    exact run fun u => ends_ite (ends_then _ fun _ => ends_ite h (ends_ite h (ends_ite (ends_any _ fun _ => h)
      (ends_then _ fun _ => ends_bind (hk.go _ _ _ h) fun _ h => h)))) h
  | reply =>
    refine run fun u => ends_ite (ends_ite h (ends_bind (hk.reply _ _ _ _ h) fun ⟨o, y⟩ hy => ?_)) h
    rcases o with _ | ⟨v, _ | w⟩
    · exact hy
    · exact ends_map (commits_stay hk _ _ _ _ _ _ (.inl hy)) fun _ h => h
    · exact hy
  | ready => exact run fun u => ends_ite (ends_then _ fun _ => ends_ite (ends_map (hk.finish _ _ _ h) fun _ h => h) h) h
  | «open» => exact run fun u => ends_ite (ends_map (hk.shows _ _ _ _ _ _ h) fun _ h => h) h

theorem acts_stay (hk : Marked k bad) (c : E.Call) (s : Shade E τ) (h : bad s.x) : Leaves (fun r => bad r.2.x) (acts X k c s) := by
  rcases c with (z | z) | ask
  · exact ends_any _ fun _ => h
  · exact ends_any _ fun _ => h
  have run {i n} {f : Course G → Code E (E.Answer × Shade E τ)} (hf : ∀ u, Leaves (fun r => bad r.2.x) (f u)) :
      Leaves (fun r => bad r.2.x) ((s.runs i n).elim (pure (Answer.refused, s)) f) := by
    cases s.runs i n
    · exact h
    · exact hf _
  cases ask with
  | fix => exact ends_map (ends_via (hk.fix _ _ _ h) _) fun _ h => h
  | draw => exact ends_map (ends_via (hk.draw _ _ h) _) fun _ h => h
  | result => exact ends_any _ fun _ => h
  | start i name priv =>
    refine ends_bind (ends_via (hk.start _ _ _ _ h) _) fun ⟨o, y⟩ hy => ?_
    rcases o with _ | ⟨n, r, rid⟩
    · exact hy
    · exact ends_map (commitsC_stay hk _ _ _ _ _ (.inl hy)) fun _ h => h
  | root | entry => exact run fun u => ends_ite (ends_any _ fun _ => h) h
  | pads => exact run fun u => ends_ite h h
  | list =>
    exact run fun u => ends_ite (ends_then _ fun _ => ends_ite h (ends_ite h (ends_ite (ends_any _ fun _ => h)
      (ends_then _ fun _ => ends_bind (ends_via (hk.go _ _ _ h) _) fun _ h => h)))) h
  | reply =>
    refine run fun u => ends_ite (ends_ite h (ends_bind (ends_via (hk.reply _ _ _ _ h) _) fun ⟨o, y⟩ hy => ?_)) h
    rcases o with _ | ⟨v, _ | w⟩
    · exact hy
    · exact ends_map (commitsC_stay hk _ _ _ _ _ (.inl hy)) fun _ h => h
    · exact hy
  | ready => exact run fun u => ends_ite (ends_then _ fun _ => ends_ite (ends_map (ends_via (hk.finish _ _ _ h) _) fun _ h => h) h) h
  | «open» => exact run fun u => ends_ite (ends_then _ fun _ => ends_map (ends_via (hk.shows _ _ _ _ _ _ h) _) fun _ h => h) h

end RobustTools.Proof.Batch.Strict
