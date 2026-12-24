import KeyMoves.Proof.LeadGoes

/-! # The runs of the good roles as the coordinator holds them: the task, complaints and disclosure -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {v : Invite T} {good : Role → Bool} {s s' : State T} {y : Talk T} {t : Task T} {i j l : Role} {r r' : Run T} {S : Prop}

theorem Sure.is {α β : Type} {c : Code T α} {a} {f : α → Code T β} (h : c = Pure.pure a) (hf : Sure (f a)) : Sure (c >>= f) := by rw [h, pure_bind]; exact hf
theorem State.Live.at {p n i} (h : s.Live D p n r) (e : r.step = i) : s.run D p n i = pure r := e ▸ h.code
theorem State.Live.rows {p n i old new} (h : s.Live D p n r) (e : r.step = i) (ro : r.Rows old new) : s.rowsRun D p n i = pure (r, old, new) := by
  obtain ⟨_, _, _, _, ro⟩ := ro; simp only [State.rowsRun, h.at e, pure_bind, ro]
theorem State.Live.setup {p n i K kind I} (h : s.Live D p n r) (e : r.step = i) (iv : r.invite = .setup K kind I) :
    s.setupRun D p n i = pure (r, K, kind, D.forest K kind r.sets.1) := by simp only [State.setupRun, h.at e, pure_bind, iv]
theorem Kept.lives {p n m} (a : Kept p n s s') (h : s.Live D p m r) (e : (s'.place p).runs m = some r') : s'.Live D p m r' :=
  let ⟨K, j, b⟩ := h.sits; ⟨⟨K, j, a.sits b⟩, e⟩
theorem roles_nodup (S S' : Finset ℕ) : (roles S S').Nodup :=
  List.nodup_append.2 ⟨(rising_nodup S).map fun _ _ e => congrArg Role.index e, (rising_nodup S').map fun _ _ e => congrArg Role.index e, by
    simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; nofun⟩
theorem Invite.invited_nodup (v : Invite T) : v.invited.Nodup := by cases v <;> exact roles_nodup ..
theorem peers_symm (h : l ∈ v.peers j) (hj : j ∈ v.invited) : j ∈ v.peers l :=
  let ⟨_, a, b⟩ := mem_peers.1 h; mem_peers.2 ⟨hj, a.symm, fun c => b c.symm⟩

/-- The premises on the good roles of an invitation. A place that is good is good under both its numbers. -/
structure Troupe (D : Design T) (v : Invite T) (good : Role → Bool) (st : State T) : Prop where
  sits : ∀ j ∈ v.invited, good j = true → st.Sits D (v.owner j) (v.side j.new) j.index
  loads : ∀ j ∈ v.invited, good j = true → ∃ point, (st.place (v.owner j)).Loads v j.new point
  (lines : ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome) (sides : ∀ b, (v.side b).Admissible D)
  both : ∀ i ∈ v.invited, ∀ l ∈ v.invited, good i = true → (v.side l.new, l.index) = (v.side i.new, i.index) → good l = true
theorem Kept.loads {p n b point} (a : Kept p n s s') (h : (s.place p).Loads v b point) : (s'.place p).Loads v b point := by
  cases v
  · exact h
  · obtain ⟨G, e⟩ := Option.isSome_iff_exists.1 h.1
    refine ⟨by rw [a.gen _ _ e]; rfl, ?_⟩
    cases b
    exacts [let ⟨row, u, w⟩ := h.2; ⟨row, a.rows _ _ u, w⟩, h.2]
theorem Troupe.calm {num} (c : Troupe D v good s) (a : Calm v good num s s') : Troupe D v good s' :=
  { c with sits := fun j h g => (a.kept j h g).sits (c.sits j h g), loads := fun j h g => (c.loads j h g).imp fun _ => (a.kept j h g).loads }

/-- The run of the role `j` holds the leaves that the coordinator holds. -/
structure Talk.Fits (v : Invite T) (y : Talk T) (j : Role) (r : Run T) : Prop where
  (invite : r.invite = v) (me : r.me = j) (list : r.list = y.list)
  out : ∀ l ∈ v.peers j, r.out l = some (y.leaf j l)
  got : ∀ l ∈ y.cast, l ∈ v.peers j → r.got l = some (y.leaf l j)
/-- What rounds 0 and 1 leave. If `S` fails, good roles may have refused. -/
structure Talked (D : Design T) (A : Cheats T X) (S : Prop) (v : Invite T) (good : Role → Bool) (y : Talk T) (st : State T) : Prop where
  (nodup : y.cast.Nodup) (invited : ∀ l ∈ y.cast, l ∈ v.invited) (apart : Apart v good y.cast y.num) (fair : Just S A good v.invited y.found)
  sublist : y.cast.Sublist v.invited
  split : ∀ l ∈ v.invited, l ∈ y.cast ↔ l ∉ y.found.map (·.1)
  sides : ∀ j ∈ y.cast, good j = true → (∀ b, (v.side b).Admissible D) ∧ ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome
  run : ∀ j ∈ y.cast, good j = true → ∃ r, Alive D S (v.owner j) (y.num j) r st ∧ r.step = 1 ∧ y.Fits v j r ∧
    ∀ l ∈ y.cast, l ∈ y.list.map Prod.fst ∧ l ∉ r.disputed ∧ (v.side l.new, l.index) ∉ r.opened
/-- The same after the task `t`. -/
structure Talk.Plays (D : Design T) (v : Invite T) (y : Talk T) (t : Task T) (j : Role) (r : Run T) : Prop extends y.Fits v j r where
  (task : r.task = some t) (rid : r.rid = (y.replay D v t j).rid) (cast : ∀ l, l ∈ r.cast ↔ l ∈ y.cast) (two : 2 ≤ r.step)
theorem Talk.Plays.next {p n x} (a : y.Plays D v t j r) (b : r.Next D s p n x r') : y.Plays D v t j r' := by
  obtain ⟨le, g, -⟩ := b.grows
  have two := a.two
  obtain ⟨u, w, -⟩ := g.one (by omega)
  exact ⟨⟨g.invite.trans a.invite, g.me.trans a.me, u.trans a.list, g.out ▸ a.out, w ▸ a.got⟩, (g.two two).1.trans a.task, (g.two two).2.trans a.rid,
    g.cast two ▸ a.cast, two.trans le⟩
theorem Talk.Plays.sets (a : y.Plays D v t j r) : r.sets = t.sets := by simp only [Run.sets, a.task]; rfl
theorem Talk.Plays.key (a : y.Plays D v t j r) (c : l ∈ y.cast) (p : l ∈ v.peers j) : r.key D l = (y.replay D v t j).key D l := by
  simp only [Run.key, a.out l p, a.got l c p, a.me, a.rid]; rfl
theorem Talk.key_symm (ne : i ≠ l) (nn : ¬ (i.new = true ∧ l.new = true)) : (y.replay D v t i).key D l = (y.replay D v t l).key D i := by
  obtain ⟨_ | _, i⟩ := i <;> obtain ⟨_ | _, l⟩ := l <;> simp [Run.key, Talk.replay] at ne nn ⊢
  rcases lt_trichotomy i l with o | o | o
  · simp [o, o.not_gt]
  · exact (ne o).elim
  · simp [o, o.not_gt]
theorem Talk.Fits.hears (a : y.Fits v j r) (c : l ∈ y.cast) (p : l ∈ v.peers j) {n x} :
    r.Hears D s n l x ↔ s.Tagged D (y.leaf j l).tagKey (.tag n l j r.th (y.leaf l j).ct x) := by
  simp only [Run.Hears, a.out l p, a.got l c p, a.me, Option.mem_def, Option.some.injEq, exists_eq_left']
theorem Talk.Fits.tags (a : y.Fits v j r) (c : l ∈ y.cast) (p : l ∈ v.peers j) {n x xs} (e : (l, x) ∈ xs) :
    ((y.leaf l j).tagKey, .tag n j l r.th (y.leaf j l).ct x) ∈ r.tags n xs := mem_tags.2 ⟨l, x, _, _, e, a.out l p, a.got l c p, by rw [a.me]⟩
theorem Talk.valid_good {X} {A : Cheats T X} {good : Role → Bool} {x n th i e} (g : good i = true) :
    y.valid D A good s x n th i l e = true ↔ ((y.leaf l i).tagKey, D.H (.tag n i l th (y.leaf i l).ct e)) ∈ s.logs.tags := by
  simp only [Talk.valid, g, if_true, decide_eq_true_eq]
theorem Talk.valid_tagged {X} {A : Cheats T X} {good : Role → Bool} {x n th i e} (h : y.valid D A good s x n th i l e = true) :
    s.Tagged D (y.leaf l i).tagKey (.tag n i l th (y.leaf i l).ct e) := by
  unfold Talk.valid at h; dsimp only at h; split at h
  exacts [.inr (of_decide_eq_true h), (of_decide_eq_true h).2]

theorem sure_takeTask {p n} (live : s.Live D p n r) (step : r.step = 1) (takes : r.invite.Takes D (s.place p).gen t) (me : r.me ∈ roles t.sets.1 t.sets.2)
    (cast : ∀ l ∈ roles t.sets.1 t.sets.2, l ∈ r.list.map Prod.fst ∧ l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened) :
    Sure (takeTask D s p n t) := by
  refine .is (live.at step) ?_
  unfold Invite.Takes at takes
  rcases e : r.invite with _ | _ <;> cases t <;> simp only [e] at takes ⊢
  · exact .guard takes (.guard ⟨me, e ▸ cast⟩ (.pure _))
  · obtain ⟨G, a, b⟩ := takes; exact .some a (.guard b (.guard ⟨me, e ▸ cast⟩ (.pure _)))
theorem Invite.Takes.later {p} (h : v.Takes D (s.place p).gen t) (b : Before s s') : v.Takes D (s'.place p).gen t := by
  unfold Invite.Takes at h ⊢; split <;> simp only at h <;> first | exact h | exact let ⟨G, a, c⟩ := h; ⟨G, b.gen _ _ a, c⟩
/-- The good roles that are not late take the task, or refuse it if `S` fails. -/
theorem Goes.tasksMay (hH : Injective D.H) {out} (e : Goes ok (KeyMoves.doAll D C A good y.cast fun j => .takeTask (v.owner j) (y.num j) t) z out z')
    (h : Reached D C z.2) (c : Talked D A S v good y z.2.1) (sets : ∀ l, l ∈ roles t.sets.1 t.sets.2 ↔ l ∈ y.cast)
    (takes : S → ∀ j ∈ y.cast, good j = true → v.Takes D (z.2.1.place (v.owner j)).gen t) :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ out.lookup w.1 = some none ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true →
      if A.late z.1 j then out.lookup j = some none else (out.lookup j = some none ∧ ¬ S ∧ ∃ r, Alive D S (v.owner j) (y.num j) r z'.2.1 ∧ r.step = 1) ∨
        ∃ o, out.lookup j = some (some o) ∧ ∃ r, z'.2.1.Live D (v.owner j) (y.num j) r ∧ r.step = 2 ∧ y.Plays D v t j r ∧ r.th = r.rid ∧
          v.Takes D (z'.2.1.place (v.owner j)).gen t := by
  obtain ⟨a, b, d, f, g⟩ := e.doAllMay hH h c.apart c.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩) (E := ¬ S)
    (P := fun j s => ∃ r, Alive D S (v.owner j) (y.num j) r s ∧ r.step = 1 ∧ y.Fits v j r ∧ (S → v.Takes D (s.place (v.owner j)).gen t) ∧
      ∀ l ∈ y.cast, l ∈ y.list.map Prod.fst ∧ l ∉ r.disputed ∧ (v.side l.new, l.index) ∉ r.opened)
    (Q := fun j _ s => ∃ r, s.Live D (v.owner j) (y.num j) r ∧ r.step = 2 ∧ y.Plays D v t j r ∧ r.th = r.rid ∧ v.Takes D (s.place (v.owner j)).gen t)
    (fun j hj g _ => let ⟨r, a, b, d, u⟩ := c.run j hj g; ⟨r, a, b, d, fun s => takes s j hj g, u⟩)
    (fun j s s' k ⟨r, a, b, d, u, w⟩ => ⟨r, a.lasts k.lasts, b, d, fun s => (u s).later k.toBefore, w⟩)
    (fun j _ s s' k ⟨r, a, b, d, f, u⟩ => ⟨r, k.live a, b, d, f, u.later k.toBefore⟩)
    fun j hj _ k s tr h ⟨r, a, b, d, u, w⟩ => ⟨fun no s => sure_takeTask (a.live s) b (d.invite ▸ u s) (d.me ▸ (sets j).2 hj)
      (by rw [d.list, d.invite]; exact fun l hl => w l ((sets l).1 hl)) no.can, fun o s' e => by
      have did := Can.did e.can
      have kept := did.kept hH h (p := v.owner j) (n := none) ⟨nofun, nofun⟩
      cases did with | takeTask live next =>
      replace a := a.resolve_right (·.2.not_live live)
      cases a.run.symm.trans live.run
      cases next with | takeTask _ took _ _ name =>
      exact ⟨_, kept.lives a putRun_run, rfl, ⟨{ d with }, rfl, by rw [name, d.invite, d.list]; rfl, sets, le_rfl⟩, rfl, (d.invite ▸ took).later kept.toBefore⟩⟩
  refine ⟨a, b, d.none, f, fun j hj u => ?_⟩
  have := g j hj u
  split at this <;> rename_i c
  exacts [by rwa [if_pos c], by rw [if_neg c]; exact this.imp_left fun ⟨a, b, r, d, f, _⟩ => ⟨a, b, r, d, f⟩]
theorem Goes.tasks (hH : Injective D.H) {out} (e : Goes ok (KeyMoves.doAll D C A good y.cast fun j => .takeTask (v.owner j) (y.num j) t) z out z')
    (h : Reached D C z.2) (c : Talked D A True v good y z.2.1) (sets : ∀ l, l ∈ roles t.sets.1 t.sets.2 ↔ l ∈ y.cast)
    (takes : ∀ j ∈ y.cast, good j = true → v.Takes D (z.2.1.place (v.owner j)).gen t) :
    Reached D C z'.2 ∧ z'.1 = z.1 ∧ Calm v good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late z.1 w.1 = true ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true → A.late z.1 j = false →
      ∃ r, z'.2.1.Live D (v.owner j) (y.num j) r ∧ r.step = 2 ∧ y.Plays D v t j r ∧ r.th = r.rid ∧ v.Takes D (z'.2.1.place (v.owner j)).gen t := by
  obtain ⟨a, b, d, f, g⟩ := e.tasksMay hH h c sets fun _ => takes
  refine ⟨a, b, d, fun w => (f w).trans (and_congr_right fun m => and_congr_right fun u => and_congr_left' ?_), fun j hj u late => ?_⟩
  · have := g _ m u
    split at this <;> rename_i c
    · exact iff_of_true this c
    · exact iff_of_false (fun e => this.elim (·.2.1 trivial) fun ⟨_, u, _⟩ => nomatch e.symm.trans u) c
  · have := g j hj u
    rw [if_neg (by simp [late])] at this
    exact let ⟨_, _, w⟩ := this.resolve_left (·.2.1 trivial); w

end KeyMoves
