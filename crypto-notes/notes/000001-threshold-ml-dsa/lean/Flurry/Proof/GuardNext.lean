import Flurry.Proof.GuardDefs
import Common.Oracle
import Common.MLDSA
import Common.Prog
import Common.Basic
import Common.Laws
/-! # Guards: each step of the code without guards keeps the history tidy, or makes the run bad -/
noncomputable section
open Common
namespace Flurry.Guard
open Classical Finset Function
variable {G : Setting} {α β : Type} {P : Option β × Mem G × Mid G → Prop} {m : Mem G} {K : Mid G}

abbrev Whole (G : Setting) := Act (Mem G × Mid G) (Plain G)
theorem run_mem (f : Mem G → Whole G β) : (mem >>= f).run (m, K) = (f m).run (m, K) := by rw [act_run_bind]; rfl
theorem run_put (m' : Mem G) (f : Unit → Whole G β) : (put m' >>= f).run (m, K) = (f ()).run (m', K) := by
  rw [act_run_bind]; rfl
theorem run_need {σ : Type} (o : Option α) (f : α → Act σ (Plain G) β) (s : σ) :
    (need o >>= f).run s = o.elim (pure (none, s)) fun a => (f a).run s := by rw [act_run_bind]; cases o <;> rfl
theorem run_test {σ : Type} (p : Prop) (f : Unit → Act σ (Plain G) β) (s : σ) :
    (test p >>= f).run s = if p then (f ()).run s else pure (none, s) := by
  rw [test, run_need]; split_ifs <;> rfl
theorem run_sec (p : MidAct G α) (f : α → Whole G β) : (sec p >>= f).run (m, K) =
    p.run K >>= fun r => r.1.elim (pure (none, m, r.2)) fun a => (f a).run (m, r.2) := by
  rw [act_run_bind, sec_run, bind_map_left]; congr 1; funext r; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem lv_need {o : Option α} {f : α → Whole G β} {s} (hn : P (none, s)) (h : ∀ a, o = some a → Leaves P ((f a).run s)) :
    Leaves P ((need o >>= f).run s) := by
  rw [run_need]; cases o; exacts [hn, h _ rfl]
theorem lv_test {p : Prop} {f : Unit → Whole G β} {s} (hn : P (none, s)) (h : p → Leaves P ((f ()).run s)) :
    Leaves P ((test p >>= f).run s) := by
  rw [run_test]; split_ifs with c; exacts [h c, hn]
theorem lv_sec {p : MidAct G α} {f : α → Whole G β} {T : Option α × Mid G → Prop} (hp : Leaves T (p.run K))
    (hn : ∀ K', T (none, K') → P (none, m, K')) (h : ∀ a K', T (some a, K') → Leaves P ((f a).run (m, K'))) :
    Leaves P ((sec p >>= f).run (m, K)) := by
  rw [run_sec]
  refine leaves_bind' hp ?_
  rintro ⟨_ | a, K'⟩ t; exacts [hn _ t, h _ _ t]
/-- A quiet act inside a step that began at K0 and whose refusals leave the history m. -/
theorem lv_quiet {p : MidAct G α} {f : α → Whole G β} {K0 : Mid G} (hp : Quiet p) (h0 : Same K0 K)
    (hn : ∀ K', Same K0 K' → P (none, m, K')) (h : ∀ a K', Same K0 K' → Leaves P ((f a).run (m, K'))) :
    Leaves P ((sec p >>= f).run (m, K)) :=
  lv_sec (hp K) (fun K' t => hn K' (h0.same t)) fun a K' t => h a K' (h0.same t)
/-- A change of the history that no test of Tidy reads, but for a longer list of finished keys. -/
theorem Next.frame {m' : Mem G} {K' : Mid G} {l} (h : Grew l [] K K') (o : m'.offers = m.offers) (t : m'.tokens = m.tokens)
    (e : m'.opened = m.opened) (r : m'.revealed = m.revealed) (f : m.finished ⊆ m'.finished)
    (i : m.invited.Sublist m'.invited) : Next (m, K) (m', K') :=
  ⟨fun b => b.grew h i, fun j => have j := j.same h
    .inl ⟨fun _ _ _ _ _ x => f (j.kept _ _ _ _ _ x), e ▸ j.keys, o ▸ e ▸ j.offer, e ▸ j.opened, t ▸ r ▸ j.token,
      r ▸ j.revealed⟩⟩
variable (A : Mat)
theorem shut_grew (st x v) : Leaves (fun r => ∃ o, r.1 = some o ∧ Grew [o.1] [] K r.2) ((shut m st x v).run K) := by
  simp only [shut, act_run_bind, up_run, modify_run, act_run_pure, bind_map_left, pure_bind]
  exact leaves_bind' (leaves_true' _) fun _ _ => leaves_bind' (leaves_true' _) fun _ _ =>
    ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩
theorem offer_grew (grp i) : Leaves (fun r => (∃ l, Grew l [] K r.2) ∧ ∀ o ∈ r.1, Grew [o.1.1] [] K r.2)
    (((code A).offer m grp i).run K) := by
  show Leaves _ ((up _ >>= _ : MidAct G _).run K)
  rw [act_run_bind, up_run, bind_map_left]
  refine leaves_bind' (leaves_true' _) fun x _ => ?_
  show Leaves _ ((shut _ _ _ _ >>= _ : MidAct G _).run K)
  rw [act_run_bind]
  refine leaves_bind' (shut_grew _ _ _) ?_
  rintro ⟨_, K'⟩ ⟨o, rfl, h⟩
  show Leaves _ ((each _ _ >>= _ : MidAct G _).run K')
  rw [act_run_bind]
  refine leaves_bind' (Quiet.each (f := fun j => byPair m i j (.deal grp i j o.1)) (fun _ => quiet_byPair _ _ _ _) K') ?_
  rintro ⟨_ | u, K''⟩ h'
  · exact ⟨⟨_, h.same h'⟩, fun _ x => by cases x⟩
  · exact ⟨⟨_, h.same h'⟩, fun _ x => by cases x; exact h.same h'⟩
theorem commit_grew (k) : Leaves (fun r => ∃ o, r.1 = some o ∧ Grew [o.1] [] K r.2) (((code A).commit m k).run K) := by
  show Leaves _ ((up _ >>= _ : MidAct G _).run K)
  rw [act_run_bind, up_run, bind_map_left]
  exact leaves_bind' (leaves_true' _) fun x _ => shut_grew _ _ _
theorem keep_grew (κ k r g sum) : Leaves (fun x => (x.1 = none → Same K x.2) ∧
    (x.1 ≠ none → ∃ b, Grew [] [(k.i, k.grp, r, k.ds, b)] K x.2)) (((code A).keep m κ k r g sum).run K) := by
  show Leaves _ ((baseOf _ _ _ _ >>= _ : MidAct G _).run K)
  rw [act_run_bind]
  refine leaves_bind' (quiet_baseOf _ _ _ _ K) ?_
  rintro ⟨_ | b, K'⟩ h
  · exact ⟨fun _ => h, fun x => (x rfl).elim⟩
  · show Leaves _ ((modify _ >>= _ : MidAct G _).run K')
    rw [act_run_bind, modify_run, pure_bind]
    exact leaves_map' _ fun _ => ⟨fun x => (by cases x), fun _ => ⟨b, h.grew ⟨fun _ x => x, rfl, rfl⟩⟩⟩
theorem key_logged (e : Opening G) : Leaves (fun r => Same K r.2 ∧ ∃ kid, r.1 = some kid ∧ (Sum.inl (GIn.key e), kid) ∈ r.2.log)
    (((code A).callG (.key e)).run K) :=
  leaves_map' _ fun v => ⟨⟨fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩, v, rfl, List.mem_cons_self⟩
/-- A digest that is put before fresh is new, or the run is bad. -/
theorem new_or_bad {d : Dig} {K' : Mid G} (h : Grew [d] [] K K') (m' : Mem G) : d ∉ K.fresh ∨ Bad (m', K') := by
  by_cases c : d ∈ K.fresh
  · refine .inr (.inr (.inl fun a => ?_))
    have : K'.fresh.Nodup := a
    rw [h.2.1] at this
    exact (List.nodup_cons.1 this).1 c
  · exact .inl c
theorem head_mem {d : Dig} {K' : Mid G} (h : Grew [d] [] K K') : d ∈ K'.fresh := h.2.1 ▸ List.mem_cons_self
theorem next_offer {K' : Mid G} (a : Offer G) (h : Grew [a.sent.1] [] K K') :
    Next (m, K) ({ m with next := m.next + 1, offers := update m.offers m.next (some a) }, K') := by
  refine ⟨fun b => b.grew h (.refl _), fun j => (new_or_bad h _).imp_left fun new => ?_⟩
  have j' := j.same h
  refine ⟨j'.kept, j'.keys, fun o b hb => ?_, j'.opened, j'.token, j'.revealed⟩
  have old (o' a') (x : update m.offers m.next (some a) o' = some a') : o' = m.next ∧ a' = a ∨
      o' ≠ m.next ∧ m.offers o' = some a' := by
    by_cases c : o' = m.next
    · subst c; simp at x; exact .inl ⟨rfl, x.symm⟩
    · rw [update_of_ne c] at x; exact .inr ⟨c, x⟩
  rcases old o b hb with ⟨rfl, rfl⟩ | ⟨_, x⟩
  · refine ⟨head_mem h, fun e he y => new (y ▸ j.opened e he), fun o' a' y z => ?_⟩
    rcases old o' a' y with ⟨y, -⟩ | ⟨-, y⟩; exacts [y, (new (z ▸ (j.offer _ _ y).1)).elim]
  · refine ⟨(j'.offer _ _ x).1, (j.offer _ _ x).2.1, fun o' a' y z => ?_⟩
    rcases old o' a' y with ⟨-, rfl⟩ | ⟨-, y⟩; exacts [(new (z ▸ (j.offer _ _ x).1)).elim, (j.offer _ _ x).2.2 _ _ y z]
theorem next_commit {K' : Mid G} (a : Token G) (h : Grew [a.cm] [] K K') :
    Next (m, K) ({ m with next := m.next + 1, tokens := update m.tokens m.next (some a) }, K') := by
  refine ⟨fun b => b.grew h (.refl _), fun j => (new_or_bad h _).imp_left fun new => ?_⟩
  have j' := j.same h
  refine ⟨j'.kept, j'.keys, j'.offer, j'.opened, fun o b hb hb' => ?_, j'.revealed⟩
  have old (o' a') (x : update m.tokens m.next (some a) o' = some a') : o' = m.next ∧ a' = a ∨
      o' ≠ m.next ∧ m.tokens o' = some a' := by
    by_cases c : o' = m.next
    · subst c; simp at x; exact .inl ⟨rfl, x.symm⟩
    · rw [update_of_ne c] at x; exact .inr ⟨c, x⟩
  rcases old o b hb with ⟨rfl, rfl⟩ | ⟨_, x⟩
  · refine ⟨head_mem h, fun e he y => new (y ▸ j.revealed e he), fun o' a' y w z => ?_⟩
    rcases old o' a' y with ⟨y, -⟩ | ⟨-, y⟩; exacts [y, (new (z ▸ (j.token _ _ y w).1)).elim]
  · refine ⟨(j'.token _ _ x hb').1, (j.token _ _ x hb').2.1, fun o' a' y w z => ?_⟩
    rcases old o' a' y with ⟨-, rfl⟩ | ⟨-, y⟩
    exacts [(new (z ▸ (j.token _ _ x hb').1)).elim, (j.token _ _ x hb').2.2 _ _ y w z]
theorem next_open {K' : Mid G} {o a e kid} (keys sums) (h : Same K K') (ha : m.offers o = some a) (he : a.sent.1 = e.ds a.i)
    (hl : (Sum.inl (GIn.key e), kid) ∈ K'.log) :
    Next (m, K) ({ m with
      offers := update m.offers o none, keys := keys, opened := (a.i, kid, e) :: m.opened, sums := sums }, K') := by
  refine ⟨fun b => b.grew h (.refl _), fun j => .inl ?_⟩
  have j := j.same h
  have old (o' a') (x : update m.offers o none o' = some a') : o' ≠ o ∧ m.offers o' = some a' := by
    by_cases c : o' = o
    · subst c; simp at x
    · rw [update_of_ne c] at x; exact ⟨c, x⟩
  refine ⟨j.kept, List.forall_mem_cons.2 ⟨hl, j.keys⟩, fun o' b hb => ?_,
    List.forall_mem_cons.2 ⟨he ▸ (j.offer _ _ ha).1, j.opened⟩, j.token, j.revealed⟩
  obtain ⟨c, x⟩ := old _ _ hb
  exact ⟨(j.offer _ _ x).1, List.forall_mem_cons.2 ⟨fun y => c ((j.offer _ _ ha).2.2 _ _ x (by rw [he]; exact y.symm)),
    (j.offer _ _ x).2.1⟩, fun o'' a'' y => (j.offer _ _ x).2.2 _ _ (old _ _ y).2⟩
/-- A token leaves, or is bound to a request that lists it. -/
theorem next_token {K' : Mid G} {m' : Mem G} {τ a'} (h : Same K K') (o : m'.offers = m.offers) (e : m'.opened = m.opened)
    (f : m'.finished = m.finished) (i : m'.invited = m.invited) (t : m'.tokens = update m.tokens τ a')
    (hb : ∀ x ∈ a', x.bound ≠ none)
    (r : ∀ x ∈ m'.revealed, x ∈ m.revealed ∨ ∃ a, m.tokens τ = some a ∧ a.bound = none ∧ a.cm = x.2.2.2.L x.1) :
    Next (m, K) (m', K') := by
  refine ⟨fun b => b.grew h (i ▸ .refl _), fun j => .inl ?_⟩
  have j := j.same h
  have old (o' x) (y : m'.tokens o' = some x) (w : x.bound = none) : o' ≠ τ ∧ m.tokens o' = some x := by
    rw [t] at y
    by_cases c : o' = τ
    · subst c; rw [update_self] at y; exact (hb x y w).elim
    · rw [update_of_ne c] at y; exact ⟨c, y⟩
  refine ⟨f ▸ j.kept, e ▸ j.keys, o ▸ e ▸ j.offer, e ▸ j.opened, fun o' b y w => ?_, fun x hx => ?_⟩
  · obtain ⟨c, z⟩ := old _ _ y w
    refine ⟨(j.token _ _ z w).1, fun x hx => ?_, fun o'' a'' y' w' => (j.token _ _ z w).2.2 _ _ (old _ _ y' w').2 w'⟩
    rcases r x hx with hx | ⟨a, ha, hn, hc⟩
    · exact (j.token _ _ z w).2.1 x hx
    · exact fun u => c ((j.token _ _ ha hn).2.2 _ _ z w (by rw [hc, u]))
  · rcases r x hx with hx | ⟨a, ha, hn, hc⟩
    · exact j.revealed x hx
    · exact hc ▸ (j.token _ _ ha hn).1
theorem next_finish {K' : Mid G} {i grp r ds b} (keys) (h : Grew [] [(i, grp, r, ds, b)] K K') :
    Next (m, K) ({ m with keys := keys, finished := (i, grp, r, ds) :: m.finished }, K') := by
  refine ⟨fun b => b.grew h (.refl _), fun j => .inl ⟨fun _ _ _ _ _ x => ?_, fun e he => h.1 (j.keys e he),
    fun o a x => ⟨h.mem (j.offer o a x).1, (j.offer o a x).2⟩, fun e x => h.mem (j.opened e x),
    fun o a x y => ⟨h.mem (j.token o a x y).1, (j.token o a x y).2⟩, fun e x => h.mem (j.revealed e x)⟩⟩
  rw [show K'.kept = _ from h.2.2] at x
  rcases List.mem_cons.1 x with x | x
  · cases x; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (j.kept _ _ _ _ _ x)
end Flurry.Guard
