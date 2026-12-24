import Refine.StatelessKeygen.Proof.RestartInv
/-! # Each step keeps the invariant -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical
open nunatak_stateless (Abort)

variable {C : Calls} {j : ℕ} {u : Purpose} {sk : Bytes} {p : Party}
/-- The outcome y keeps the invariant, and the final state changes only under a reply that ends a whole request. -/
def Fine (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes) (p : Party) (y : Out Reply) : Prop :=
  Good C j u sk p y.2 ∧ (y.2.final = p.final ∨ ∀ r, y.1 = .ok r → ¬ r.GoesOn)
theorem still (h : Inv C j u sk p) (x) : Fine C j u sk p (x, p) := ⟨.refl h, .inl rfl⟩
theorem quiet {q : Party} (h : Inv C j u sk p) (x) (b : Base C j u sk q) (c : ∀ m ∈ p.disk.commits, m ∈ q.disk.commits)
    (f : q.final = p.final) (l : q.disk.last = p.disk.last) : Fine C j u sk p (x, q) := ⟨.quiet h b c f l, .inl f⟩
theorem viewed (h : Inv C j u sk p) (x) {v : View}
    (g : Full (C.env u) j v.list v.bytes ∧ (v.cubes ≠ [] ∨ v.t ≠ [] → p.disk.commits ≠ none)) :
    Fine C j u sk p (x, { p with view := some v }) :=
  quiet h x { h.base with view := by rintro _ ⟨⟩; exact g } (fun _ => id) rfl rfl
theorem Fine.after {q : Party} {y} (a : Good C j u sk p q) (f : q.final = p.final) (b : Fine C j u sk q y) :
    Fine C j u sk p y := ⟨a.after f b.1, f ▸ b.2⟩
theorem onView (h : Inv C j u sk p) {f : View → Out Reply} (g : ∀ v ∈ p.view,
    (∀ m ∈ p.disk.commits, (C.env u).lambda m.1 = (C.env u).lambda v.list) → Fine C j u sk p (f v)) :
    Fine C j u sk p ((C.env u).onView p f) := by
  unfold Setting.onView
  split
  · split_ifs with c
    exacts [still h _, g _ ‹_› fun m hm => by_contra fun n => c ⟨m, hm, n⟩]
  · exact still h _
theorem ending (S : C.Sound j u sk) (h : Inv C j u sk p) {L b r f s} (e : (C.env u).derive L b r = .ok f)
    (c : ∃ m ∈ p.disk.commits, (C.env u).lambda m.1 = (C.env u).lambda L) (hs : Sigs.Fits s) :
    Fine C j u sk p ((C.env u).ending p f r s) := by
  refine ⟨.ending S h e c hs, .inr ?_⟩
  unfold Setting.ending
  dsimp only
  split_ifs
  · nofun
  · split
    · nofun
    · rintro _ ⟨⟩; exact id
theorem prior_wide (h : Inv C j u sk p) : ∀ b ∈ p.prior, Wide b := fun b m => by
  simp only [Party.prior, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at m
  rcases m with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [(h.base.mark x hx).1.wide, (h.base.commits x hx).1.wide]
theorem kept (h : Inv C j u sk p) {noted : Parts} (n : PartsFit j noted) : Good C j u sk p (p.keep noted) := by
  refine .quiet h { h.base with parts := fold_keeps _ _ _ (fun s i _ g => ?_) _ h.base.parts } (fun _ => id) rfl rfl
  cases e : noted i
  exacts [g, g.keep (n i _ e)]
theorem served {E : Setting} {q : Party} {x} (h : Inv C j u sk p) (e : E.serve p x = some q) :
    Good C j u sk p q ∧ q.final = p.final := by
  unfold Setting.serve at e
  split_ifs at e <;> cases e
  exacts [⟨.refl h, rfl⟩, ⟨.quiet h { h.base with } (fun _ => id) rfl rfl, rfl⟩]
theorem mem_or {α : Type} {a b : Option α} {x : α} (h : x ∈ a) : x ∈ a.or b := by cases a <;> simp_all
theorem or_cases {α : Type} {a b : Option α} {x : α} (h : x ∈ a.or b) : x ∈ a ∨ x ∈ b := by cases a <;> simp_all
theorem committed (h : Inv C j u sk p) {L b c} (g : Full (C.env u) j L b ∧ Sigs.Fits c ∧
    (C.env u).Enough 3 "commit" ((C.env u).lambda L) c) :
    Good C j u sk p { p with disk.commits := p.disk.commits.or (some (L, b, c)) } :=
  .quiet h { h.base with
    commits := fun m hm => (or_cases hm).elim (h.base.commits m) (by rintro ⟨⟩; exact g)
    view := fun v hv => ⟨(h.base.view v hv).1, fun _ => by cases p.disk.commits <;> simp⟩ } (fun _ => mem_or) rfl rfl

theorem step (S : C.Sound j u sk) (h : Inv C j u sk p) (s : Step) (z : Sized s) : Fine C j u sk p ((C.env u).step p s) := by
  have me := h.base.fixed.2.2.2.2.2
  cases s with
  | start | tags | marks => exact still h _
  | hellos hs =>
    simp only [Setting.step, Setting.onHellos]
    split_ifs
    · refine (fun g : Good C j u sk p _ ∧ _ => ⟨g.1, .inl g.2⟩) (fold_keeps
        (fun y : List Hello × Party => Good C j u sk p y.2 ∧ y.2.final = p.final) _ _ (fun y x _ g => ?_) _ ⟨.refl h, rfl⟩)
      split_ifs
      · cases e : (C.env u).serve y.2 x
        exacts [g, ⟨g.1.after g.2 (served g.1.inv e).1, (served g.1.inv e).2.trans g.2⟩]
      · exact g
    · exact still h _
  | list L d f ws =>
    obtain ⟨a, b⟩ := gathered (E := C.env u) p.disk.σ j p.disk.draw L d f (prior_wide h)
    subst me
    simp only [Setting.step, Setting.onList]
    split_ifs with c1
    any_goals exact still h _
    split
    · exact ⟨kept h b, .inl rfl⟩
    · refine .after (kept h b) rfl (viewed (kept h b).inv _ ?_)
      generalize e : Option.filter _ _ = o
      cases o with
      | none => exact ⟨full_of c1 z a ‹_›, by simp⟩
      | some v => exact h.base.view v (Option.filter_eq_some_iff.1 e).1
  | forward =>
    simp only [Setting.step, Setting.onForward]
    split_ifs
    any_goals exact still h _
    split
    · exact still h _
    · rename_i q e
      exact ⟨(served h e).1, .inl (served h e).2⟩
  | commit c o ws =>
    refine onView h fun v hv _ => ?_
    dsimp only
    by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ (C.env u).Certifies p.disk.named ((C.env u).lambda v.list) x
    · rw [if_pos c1]; exact still h _
    rw [if_neg c1]
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2]; exact still h _
    rw [if_neg c2]
    refine quiet h _ { h.base with mark := fun m hm => (or_cases hm).elim (h.base.mark m) fun g => ?_, view := ?_ }
      (fun _ => id) rfl rfl
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 g
      exact ⟨(h.base.view v hv).1, z x hx, by_contra fun n => c1 (.inr ⟨x, hx, n⟩)⟩
    · rintro _ ⟨⟩
      split_ifs
      exacts [h.base.view v hv, ⟨(h.base.view v hv).1, by simp [View.forget]⟩]
  | prove o ws =>
    refine onView h fun v hv _ => ?_
    dsimp only
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c]; exact still h _
    rw [if_neg c]
    refine viewed h _ ?_
    split_ifs
    exacts [h.base.view v hv, ⟨(h.base.view v hv).1, by simp [View.forget]⟩]
  | ends =>
    refine onView h fun v hv _ => ?_
    dsimp only
    split_ifs
    any_goals exact still h _
    split
    exacts [still h _, viewed h _ (h.base.view v hv)]
  | signProof => exact onView h fun _ _ _ => still h _
  | cubes c e =>
    refine onView h fun v hv _ => ?_
    dsimp only
    split_ifs with c1
    any_goals exact still h _
    have g := committed h ⟨(h.base.view v hv).1, z, by_contra fun n => c1 (.inl n)⟩
    exact .after g rfl (viewed g.inv _ ⟨(h.base.view v hv).1, fun _ => by cases p.disk.commits <;> simp⟩)
  | key =>
    refine onView h fun v hv _ => ?_
    dsimp only
    split_ifs with c
    · exact still h _
    · split
      exacts [still h _, viewed h _ ⟨(h.base.view v hv).1, fun _ => (h.base.view v hv).2 (.inl c)⟩]
  | final o t =>
    refine onView h fun v hv same => ?_
    split_ifs with c
    · exact still h _
    split
    · exact still h _
    rename_i f r e
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((h.base.view v hv).2 (.inr c))
    have : (C.env u).derive v.list v.bytes r = .ok f := by
      simp only [bind, Except.bind, pure, Except.pure] at e
      split at e
      · cases e
      · split at e <;> cases e
        assumption
    exact ending S h this ⟨m, hm, same m hm⟩ ⟨by simp, nofun⟩
  | repair L d f r s c =>
    obtain ⟨a, b⟩ := gathered (E := C.env u) p.disk.σ j p.disk.draw L d f (prior_wide h)
    subst me
    simp only [Setting.step, Setting.onRepair]
    split_ifs with c1 c2 c3 c4
    any_goals exact still h _
    split
    iterate 2 exact ⟨kept h b, .inl rfl⟩
    rename_i f s e
    have g := committed (kept h b).inv ⟨full_of c1 z.1 a s, z.2.2, c4.1⟩
    refine .after ((kept h b).after rfl g) rfl (ending S g.inv e ?_ z.2.1)
    change ∃ m ∈ p.disk.commits.or _, _
    cases n : p.disk.commits
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, by_contra fun x => c3 ⟨_, n, x⟩⟩]
  | pairWith x y =>
    subst me
    simp only [Setting.step, Setting.onPairWith]
    split
    · rename_i f b _ e
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      refine quiet h _ { h.base with parts := h.base.parts.keep ⟨(opened e1).1, (opened e1).2, ?_⟩ } (fun _ => id) rfl rfl
      simp [of_decide_eq_true e2]
    · exact still h _
theorem steps (S : C.Sound j u sk) : ∀ (l : List Step) {p : Party}, Inv C j u sk p → (∀ s ∈ l, Sized s) →
    Good C j u sk p ((C.env u).steps p l).2
  | [], _, h, _ => .refl h
  | [s], _, h, z => (step S h s (z s (by simp))).1
  | s :: t :: l, p, h, z => by
    have g := step S h s (z s (by simp))
    rw [Setting.steps]
    · split
      · rename_i r q e
        rw [e] at g
        split_ifs with c
        exacts [g.1.after (g.2.resolve_right fun n => n r rfl c) (steps S (t :: l) g.1.inv fun x m => z x (by simp [m])), g.1]
      · exact g.1
    · nofun
theorem next (S : C.Sound j u sk) (h : Inv C j u sk p) {q} (n : (C.env u).Next p q) : Good C j u sk p q := by
  obtain ⟨x, rfl | rfl | rfl⟩ := n
  · unfold Setting.answer
    split
    · exact .refl h
    rename_i rq e
    have z := request_sized e
    cases rq
    · exact (step S h _ z).1
    · refine (onView h fun v _ _ => ?_).1
      split
      · exact still h _
      · split_ifs
        exacts [step S h _ z, still h _]
    · exact steps S _ h z
  exacts [.finish h x, .named S h x]

end Refine.StatelessKeygen.Restart
