import MoulinCores.Proof.Engine.First.Moves
import MoulinCores.Proof.Engine.First.Stays

/-! # The moves before the message keep the relation -/
noncomputable section
namespace MoulinCores.Run.Client
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core
open Wire.First (Named tagKey)
open First (More poolOf Pooled)
variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts}
  {X : F.Rules C C'} {key : Key} {k₀ k : p.Party → F.Weights} {m m' : Mem F} {c c' : F.Copy C C'} {w w' : Wire.State (R := F.rings)}
  {s s' : First.Copy F C C'} {g g' : Wire.First.State F.rings} {T T' S S' : Tab (YV F C C')}

omit D in
theorem Rel.keyed' (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) {n} (h : Passed s.base n) : s.base.desk.book.keyed := by_contra fun z => by
  obtain ⟨o, -, -, e, -⟩ := h
  rw [(R.unkeyed z).2.2.1] at e; cases e
omit D in
theorem Rel.own (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) : Owned C c.toFront := (show s.base = c from R.base) ▸ R.owned
omit D in
theorem Rel.sync (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) : Sync (w, g) := ⟨R.boards.book, R.vault, R.noise, R.boards.lead, R.boards.tested⟩
omit D in
theorem Rel.left (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) (z) : T' (.inl z) = T (.inl z) := R.tables.other _ nofun
omit D in
/-- The relation after a move, from what the move changes. -/
theorem Rel.grow (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) (fine : Fine c w.1) (base : s'.base = c') (more : s'.more = m'.more) (kept : m'.kept = m.kept)
    (sy : Sync (w', g')) (kp : Keeps g g') (td : Tied T T' S S') (st : Stays c c') (ow : Owned C c'.toFront)
    (book : c'.desk.book.key = c.desk.book.key ∧ (c'.desk.book.keyed ↔ c.desk.book.keyed))
    (un : c.desk.book.key = none → c'.salts = c.salts ∧ c'.orders = c.orders ∧ c'.func.store = c.func.store)
    (same : m'.more.key = m.more.key ∧ m'.more.checked = m.more.checked ∧ m'.more.answered = m.more.answered ∧ m'.more.deposited = m.more.deposited)
    (mono : ∀ n, m.more.named n ≠ none → m'.more.named n ≠ none)
    (pool : ∀ n o, c'.orders[n]? = some o → o.program = .nonces → c.orders[n]? = some o ∧ g'.desk.pool n = g.desk.pool n ∨
      ∃ n' r, poolOf c.toFront o = some n' ∧ g'.desk.pool n = n' ∧ c.desk.book.requests[n']? = some r ∧ r.program = .kits ∧ r.crew = o.crew ∧
        m.more.named n' ≠ none)
    (first : (g'.desk.named none = g.desk.named none ∨ ∃ n e, g'.desk.named none = some (s'.naming n e) ∧ c.desk.book.keyed) ∧
      ∀ n, m'.more.named n ≠ none → m.more.named n = none → (g'.desk.named none).isSome)
    (named : ∀ n, m'.more.named n = m.more.named n ∧ g'.desk.named (some n) = g.desk.named (some n) ∨
      ∃ e, m'.more.named n = some e ∧ g'.desk.named (some n) = some (s'.naming n e) ∧ Passed c' n)
    (passed : ∀ j n, c'.desk.book.status j n = .passed → c.desk.book.status j n = .passed ∧ s'.shown j n = s.shown j n ∨
      m'.more.named n ≠ none ∧ ∃ i out, c'.runs j i = some n ∧ c'.func.stand j i = .passed out ∧ s'.shown j n = out.shown)
    (helps : ∀ j i o, m'.more.helps j i = some o → m.more.helps j i = some o ∨ On c'.func j i o)
    (taken : ∀ j n, (j, n) ∈ m'.more.taken → (j, n) ∈ m.more.taken ∧ m'.helped j n = m.helped j n ∨ Passed c' n ∧ ∃ o, c'.orders[n]? = some o ∧
      m'.helped j n = some (helperOf c' g'.vault j n o) ∧ ∀ q y, c'.desk.book.requests[n]? = some q → q.New n y → y ∈ g'.desk.book.made)
    (phase : ∀ j a v, c'.desk.book.phase j a = some (.after p.last, v) → c.desk.book.phase j a = some (.after p.last, v)) :
    Rel k₀ ((m', (c', w'), k), S) ((s', g'), S') := by
  obtain rfl : s.base = c := R.base
  have rm : s.more = m.more := R.more
  subst base
  simp only [← more, ← rm] at same mono pool first named passed helps taken
  have B := R.boards
  have pas {n} (h : s.more.named n ≠ none) : Passed s.base n := (B.named n).2 h
  have req {n q} (e : s'.base.desk.book.requests[n]? = some q) (h : Passed s.base n) : s.base.desk.book.requests[n]? = some q := by
    obtain ⟨o, -, -, z, -⟩ := h
    obtain ⟨-, r, e', -⟩ := fine.named n o z
    rw [e', ← e, st.requests _ _ e']
  refine ⟨rfl, more, sy.vault, sy.noise, ⟨sy.book, sy.lead, sy.tested, (kp.checked.trans B.checked).trans same.2.1.symm,
    (kp.answered.trans B.answered).trans same.2.2.1.symm, (kp.deposited.trans B.deposited).trans same.2.2.2.symm, fun n o e z => ?_, ⟨fun h e => ?_, fun n h => ?_⟩,
    fun n => ?_, fun j n e => ?_⟩, ⟨(td.2.1 _).trans R.tables.keys, fun z h => ?_, fun l => ?_⟩, fun z => ?_, fun z => ?_, fun j i o e => ?_, fun j n e => ?_,
    fun a j v q e e' => ?_, ow⟩
  · have fin {n' r} (a : poolOf s.base.toFront o = some n') (b : s.base.desk.book.requests[n']? = some r) (d : s.more.named n' ≠ none) :
        poolOf s'.base.toFront o = some n' ∧ s'.base.desk.book.requests[n']? = some r ∧ s'.more.named n' ≠ none := by
      obtain ⟨y, a₁, a₂⟩ := Option.bind_eq_some_iff.1 a
      exact ⟨Option.bind_eq_some_iff.2 ⟨y, a₁, st.batch _ _ a₂⟩, st.requests _ _ b, mono _ d⟩
    rcases pool n o e z with ⟨a, b⟩ | ⟨n', r, a₁, a₂, a₃, a₄, a₅, a₆⟩
    · obtain ⟨n', r, a₁, a₂, a₃, a₄, a₅, a₆⟩ := B.pool n o a z
      exact ⟨n', r, (fin a₁ a₃ a₆).1, b.trans a₂, (fin a₁ a₃ a₆).2.1, a₄, a₅, (fin a₁ a₃ a₆).2.2⟩
    · exact ⟨n', r, (fin a₁ a₃ a₆).1, a₂, (fin a₁ a₃ a₆).2.1, a₄, a₅, (fin a₁ a₃ a₆).2.2⟩
  · rcases first.1 with a | ⟨n, y, a, ky⟩
    · have := B.key.1 h (a ▸ e)
      rw [same.1, st.named this.1]
      exact ⟨book.2.2 this.1, this.2⟩
    · cases a.symm.trans e
      refine ⟨book.2.2 ky, rfl, rfl, ?_⟩
      simp only [First.Copy.naming]
      rcases s'.base.orders[n]? with _ | o
      · exact ⟨rfl, rfl, rfl⟩
      · simp only [Option.elim_some, holds]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · by_cases a : s.more.named n = none
    · exact first.2 n h a
    · rcases first.1 with b | ⟨_, _, b, -⟩
      · exact b ▸ B.key.2 n a
      · rw [b]; rfl
  · rcases named n with ⟨a, b⟩ | ⟨e, a, b, d⟩
    · refine ⟨?_, fun h => (pas (a ▸ h)).mono st⟩
      rw [b, a, (B.named n).1]
      by_cases h : s.more.named n = none
      · rw [h]; rfl
      · rw [st.naming (pas h) same.1 (R.keyed' (pas h))]
    · exact ⟨by rw [a, b]; rfl, fun _ => d⟩
  · rcases passed j n e with ⟨a, b⟩ | a
    · obtain ⟨d, i, out, d₁, d₂, d₃⟩ := B.passed j n a
      exact ⟨mono _ d, i, out, st.runs _ _ _ d₁, st.func.passed d₂, b.trans d₃⟩
    · exact a
  · rcases z with z | z
    · exact td.1 z
    · exact (td.2.2 z).trans ((R.tables.other _ h).trans (td.2.1 z).symm)
  · have t := R.tables.pads l
    dsimp only at t ⊢
    rw [td.2.1, td.2.2]
    refine ⟨t.1.trans ?_, fun h => mono _ (t.2 h)⟩
    rcases e : T (.inr (.pads l)) with _ | v
    · rfl
    · rw [st.padShift (pas (t.2 (by rw [e]; rfl))) fine.orders.2.1 k l rfl]
  · have := R.unkeyed fun y => z (book.2.2 y)
    have u := un this.1
    exact ⟨book.1.trans this.1, u.1.trans this.2.1, u.2.1.trans this.2.2.1, u.2.2.trans this.2.2.2⟩
  · have := R.keyed fun y => z (book.1.trans y)
    exact ⟨book.2.2 this.1, same.1 ▸ this.2⟩
  · exact (helps j i o e).elim (fun a => (R.helps j i o a).mono st.func) id
  · rcases taken j n e with ⟨a, b⟩ | a
    · obtain ⟨d, o, d₁, d₂, d₃⟩ := R.taken j n a
      obtain ⟨-, r, e', r₁, -, r₃, -⟩ := fine.named n o d₁
      refine ⟨d.mono st, o, st.orders _ _ d₁, b.trans (d₂.trans (congrArg some (st.helperOf d j o fun i => ⟨fun h => ?_, fun h => ?_⟩).symm)),
        fun q y z₁ z₂ => kp.made.1 (d₃ q y (req z₁ d) z₂)⟩
      · exact kp.made.2.1 _ (d₃ r _ e' ⟨i, r₃ ▸ h.2, by rw [r₁, h.1]⟩)
      · exact kp.made.2.2 _ (d₃ r _ e' ⟨i, r₃ ▸ h.2, by rw [r₁, h.1]⟩)
    · exact a
  · have a₀ := phase j a v e
    have d := pas (B.passed j a.1 (R.owned.phase j a _ _ a₀).1.1).1
    have := R.kept a j v q a₀ (req e' d)
    dsimp only at this ⊢
    rw [kp.kept, kept, this, st.weighed d same.1 q a.2, st.trueMove d k a.2]

omit D in
theorem coupled_both {α β γ δ : Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {μ : PMF α} {μ' : PMF β} (h : Coupled Rel 1 0 μ μ') {f : α → γ} {f' : β → δ}
    (e : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Coupled Rel' 1 0 (μ.map f) (μ'.map f') := fun G G' h1 hG => by
  rw [mean_map, mean_map]; exact h _ _ (fun _ => h1 _) fun a b r => hG _ _ (e a b r)
variable [E : FirstDraws]
/-- The goal of `Agree`. -/
abbrev Goal (k₀ : p.Party → F.Weights) (m : Mem F) {β : Type} (a : ((β × Mem F) × Core.Right F C C') × Tab (YV F C C'))
    (b : (β × G F C C') × Tab (YV F C C')) : Prop :=
  a.1.1.2.lost = m.lost ∧ (Fine a.1.2.1.1 a.1.2.1.2.1 → a.1.1.1 = b.1.1 ∧ Rel k₀ ((a.1.1.2, a.1.2), a.2) (b.1.2, b.2))
omit E in
theorem serve_batch (y : F.Turn (F.setting C C').Adv) (u : Core.Right F C C') : (batch y).serve (serviceT N X key) u =
    (fun r => (r.1.1, (r.1.2, r.2), u.2)) <$> up (serveWire N key (Copy.move N X y u.1.1) u.1.2) := by
  simp only [batch, core, serve_call, serviceT, service, movesT, served, up, via_map, Functor.map_map]
theorem serveE_map {α β : Type} (f : α → β) (x : First.Relay F C C' α) (g) :
    serveE panel N key (f <$> x) g = (fun r => (f r.1, r.2)) <$> serveE panel N key x g := serve_map ..
/-- One move of the translator on both sides. -/
theorem agree_batch (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) (y : F.Turn (F.setting C C').Adv) (named pool) {β : Type}
    (l : y.Reply (F.Dg × ℕ) (Adv.Ans _) → β × Mem F) (r : y.Reply (F.Dg × ℕ) (Adv.Ans _) × First.Copy F C C' → β × First.Copy F C C')
    {o : MoulinCores.Call p → Prop} {Inv : Pairs F → Prop} {P} (hx : Only (Asks o) (Copy.move N X y c)) (hP : Leaves P (Copy.move N X y c))
    (ad : ∀ y u, Early y → o y → Sync u → Inv u → u.2.desk.Admits N y)
    (step : ∀ y a b u, Early y → o y → Sync u → Inv u →
      Leaves (fun r => Inv (bothAfter named pool y a b u r)) (base C N key y u.1.1.book u.1.2.1 : O F C C' _)) (hu : Inv (w, g))
    (fin : ∀ a c' w' g' S S', P (a, c') → Sync (w', g') → Inv (w', g') → Keeps g g' → Tied T T' S S' →
      Goal k₀ m ((l a, (c', w'), k), S) (((r (a, { s with base := c' })).1, (r (a, { s with base := c' })).2, g'), S')) :
    Coupled (Goal k₀ m) 1 0 (lawWith (ro law) ((l <$> batch y).serve (serviceT N X key) ((c, w), k)) T)
      (lawWith (ro law) ((fun r => (r.1.1, r.1.2, r.2)) <$> serveE panel N key (r <$> s.common N X y named pool) g) T') := by
  obtain rfl : s.base = c := R.base
  rw [serve_map, serve_batch, common_eq, serveE_map, serveE_map, Functor.map_map, Functor.map_map, Functor.map_map, lawWith_map, lawWith_map]
  refine coupled_both (couple panel N key named pool hx hP ad step (u := (w, g)) R.sync hu R.left) ?_
  rintro ⟨⟨⟨a, c'⟩, w'⟩, S⟩ ⟨_, S'⟩ ⟨⟨_, g'⟩, h₁, h₂, h₃, h₄, rfl, rfl, h₅⟩
  exact fin a c' _ g' S S' h₁ h₂ h₃ h₄ h₅

/-! ## The calls of the translator -/
omit D E in
theorem only_ideal {o} {x : MoulinCores.Call p} (h : Early x) (h' : o x) (named : ℕ → F.rings.Holds) : Only (Asks o) (ideal' (C := C) (C' := C') x named) :=
  .map _ (.call ⟨h, h'⟩)
omit D E in
theorem only_inner {o} {α : Type} (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : Only (Asks o) (inner x) := by
  unfold Frame.inner
  refine Only.via (fun z => ?_) x
  exact ⟨True.intro, fun _ => True.intro⟩
omit D E in
theorem only_each {o} {β : Type} [Zero β] (q : F.Order) {f : F.Index → F.Relay C C' β} (h : ∀ a, Only (Asks o) (f a)) : Only (Asks o) (forEach q f) :=
  .each fun a => by split_ifs; exacts [h a, trivial]
/-- Calls that name nothing and join nothing. -/
def Quiet : MoulinCores.Call p → Prop | .propose _ | .act _ (.join _) | .act _ (.pass ..) => False | _ => True
omit D E in
theorem only_make {o} (ho : ∀ x, Quiet x → o x) (c : F.Copy C C') (q rid) : Only (Asks o) (c.make q rid) := by
  simp only [Copy.make]
  split_ifs
  · split
    · exact (only_each q fun _ => .map _ (only_ideal (by trivial) (ho _ (by trivial)) _)).bind fun _ => trivial
    · exact .map _ (only_each q fun _ => .map _ (only_ideal (by trivial) (ho _ (by trivial)) _))
    · trivial
  · trivial
omit D E in
theorem only_start {o} (c : F.Copy C C') (j x) : Only (Asks o) (c.start X j x) :=
  (only_inner _).bind fun _ => (Only.sample _).bind fun _ => trivial
omit D E in
theorem quiet_admits {y : MoulinCores.Call p} (h : Early y) (q : Quiet y) (W : Wire.First.Desk F.rings) : W.Admits N y := by
  rcases y with _ | _ | ⟨n, y⟩ | _ | _ <;> first | trivial | (cases y <;> first | trivial | exact h.elim | exact q.elim)
omit D E in
theorem quiet_note {y : MoulinCores.Call p} (q : Quiet y) (W : Wire.First.Desk F.rings) (a b B r) :
    (W.note a b B y r).1.named = W.named ∧ (W.note a b B y r).1.pool = W.pool := by
  rcases y with _ | _ | ⟨n, y⟩ | _ | _ <;> first | exact ⟨rfl, rfl⟩ | exact q.elim | (cases y <;> first | exact q.elim | (cases r <;> exact ⟨rfl, rfl⟩))
/-- A move with quiet calls that changes only the copy. -/
theorem agree_quiet (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) (fine : Fine c w.1) (y : F.Turn (F.setting C C').Adv) (hy : Batch y)
    (hx : Only (Asks Quiet) (Copy.move N X y c)) (hP : Leaves (fun r => Owned C r.2.toFront ∧ r.2.orders = c.orders ∧
      (r.2.desk.book.key = c.desk.book.key ∧ (r.2.desk.book.keyed ↔ c.desk.book.keyed)) ∧
      (c.desk.book.key = none → r.2.salts = c.salts ∧ r.2.func.store = c.func.store) ∧ r.2.desk.book.phase = c.desk.book.phase ∧
      ∀ j n, r.2.desk.book.status j n = .passed → c.desk.book.status j n = .passed) (Copy.move N X y c)) :
    Coupled (Goal k₀ m) 1 0 (lawWith (ro law) (((·, m) <$> batch y).serve (serviceT N X key) ((c, w), k)) T)
      (lawWith (ro law) ((fun r => (r.1.1, r.1.2, r.2)) <$> serveE panel N key (s.common N X y) g) T') := by
  have := agree_batch (panel := panel) (key := key) R y (fun _ => {}) 0 (·, m) id (Inv := fun u => u.2.desk.named = g.desk.named ∧ u.2.desk.pool = g.desk.pool) hx
    (leaves_and hP (move_stays X fine hy)) (fun y u a b _ _ => quiet_admits a b _)
    (fun y a b u _ q _ i => leaves_imp (leaves_any _) fun r _ => ⟨(quiet_note q _ _ _ _ _).1.trans i.1, (quiet_note q _ _ _ _ _).2.trans i.2⟩) ⟨rfl, rfl⟩
    fun a c' w' g' S S' h sy i kp td => ⟨rfl, fun f => ⟨rfl, R.grow fine rfl R.more rfl sy kp td (h.2 _ f) h.1.1 h.1.2.2.1
      (fun z => ⟨(h.1.2.2.2.1 z).1, h.1.2.1, (h.1.2.2.2.1 z).2⟩) ⟨rfl, rfl, rfl, rfl⟩ (fun _ => id)
      (fun n o e _ => .inl ⟨h.1.2.1 ▸ e, congrFun i.2 n⟩) ⟨.inl (congrFun i.1 _), fun _ a b => (a b).elim⟩ (fun n => .inl ⟨rfl, congrFun i.1 _⟩)
      (fun j n e => .inl ⟨h.1.2.2.2.2.2 j n e, rfl⟩) (fun _ _ _ e => .inl e) (fun _ _ e => .inl ⟨e, rfl⟩) fun _ _ _ e => h.1.2.2.2.2.1 ▸ e⟩⟩
  rwa [id_map] at this

/-! ## Small moves -/
omit D E in
theorem adv_store (M) (z : (F.setting C C').Adv) (f : (F.setting C C').Func) : Leaves (fun r => r.2.store = f.store) (adversary M z f) := by
  cases z with
  | hash z => exact Stay.map (Stay.all _ fun _ => rfl)
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    all_goals first | rfl | exact Stay.map (Stay.all _ fun _ => rfl)
  | _ => simp only [adversary]; change Func.store _ = _; (repeat' split) <;> rfl
omit D E in
theorem ro_both {z : Y F C C'} (e : T' z = T z) : Coupled (fun a b => ∃ v, a = (v, update T z (some v)) ∧ b = (v, update T' z (some v))) 1 0
    (ro law z T) (ro law z T') := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none _ (e.trans h)]; exact coupled_maps _ fun v _ => ⟨v, by congr!, by congr!⟩
  · rw [ro_some _ h, ro_some _ (e.trans h)]
    exact Coupled.pure ⟨v, by rw [← h, update_eq_self], by rw [← h, ← e, update_eq_self]⟩
theorem agree_hash (z) : Agree panel N X key k₀ (.hash z) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R -
  have e₁ : (act panel N key c.toFront (.hash z) m).serve (serviceT N X key) ((c, w), k) =
      (fun v => ((v, m), (c, w), k)) <$> call (R := YV F C C') (.inr (.hash z)) := by
    simp only [act, after, Wire.First.look, via_call, serve_map, serve_call, serviceT, service, Functor.map_map]
  have e₂ : codeE panel N X key (.inr (.hash z)) (s, g) = (fun v => (v, s, g)) <$> call (R := YV F C C') (.inr (.hash z)) := by
    simp only [codeE, First.Copy.move, serveE, First.relay, serve_map, serve_call, E.other _ _ _ _ _ (.hash z) _ nofun, Wire.First.move, onFirst,
      Wire.First.look, via_map, via_call, Functor.map_map]
  rw [e₁, e₂, lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  refine coupled_both (ro_both (R.tables.other _ (by simp))) ?_
  rintro _ _ ⟨v, rfl, rfl⟩
  refine ⟨rfl, fun _ => ⟨rfl, { R with tables := ⟨(update_of_ne (by simp) _ _).trans R.tables.keys, fun y h => ?_, fun l => ?_⟩ }⟩⟩
  · by_cases c : y = .inr (.hash z)
    · subst c; simp
    · simp only [update_of_ne c]; exact R.tables.other y h
  · simp only [update_of_ne (show (Sum.inr (.pads l) : Y F C C') ≠ .inr (.hash z) by simp)]; exact R.tables.pads l
theorem agree_draw (j) : Agree panel N X key k₀ (.draw j) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  have ow := R.own
  refine agree_quiet R fine (.draw j) trivial ?_ ?_ <;> simp only [Copy.move] <;> split_ifs with h
  · trivial
  · exact .map _ (only_inner _)
  · exact ⟨ow, rfl, ⟨rfl, .rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => id⟩
  · exact Stay.map (Stay.all _ fun _ => ⟨ow.same rfl rfl rfl rfl rfl rfl, rfl, ⟨rfl, .rfl⟩, fun z => (h z).elim, rfl, fun _ _ => id⟩)
theorem agree_fail (j n) : Agree panel N X key k₀ (.fail j n) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  have ow := R.own
  refine agree_quiet R fine (.fail j n) trivial ?_ ?_ <;> simp only [Copy.move] <;> split
  · exact .map _ (only_ideal (by trivial) (by trivial) _)
  · trivial
  · rename_i i _
    refine Stay.map (Stay.all _ fun _ => ⟨ow.fail i j, rfl, ?_⟩)
    rcases local_fail (N := N) (C := C) c.toFront i j with e | ⟨hs, e⟩ <;> simp only [Front.book, e]
    · exact ⟨⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, trivial, fun _ _ => id⟩
    · refine ⟨⟨rfl, .rfl⟩, fun _ => ⟨trivial, trivial⟩, rfl, fun l y z => ?_⟩
      rw [status_set] at z
      split_ifs at z
      exact z
  · exact ⟨ow, rfl, ⟨rfl, .rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => id⟩
theorem agree_engine (z) : Agree panel N X key k₀ (.engine z) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  have ow := R.own
  have adv (z : (F.setting C C').Adv) (t) : let x : F.Relay C C' (Adv.Ans _ z × F.Copy C C') :=
        (fun r => (r.1, { c with func := r.2 })) <$> inner (adversary X.matching z { c.func with entry := t })
      Only (Asks Quiet) x ∧ Leaves (fun r => Owned C r.2.toFront ∧ r.2.orders = c.orders ∧
      (r.2.desk.book.key = c.desk.book.key ∧ (r.2.desk.book.keyed ↔ c.desk.book.keyed)) ∧
      (c.desk.book.key = none → r.2.salts = c.salts ∧ r.2.func.store = c.func.store) ∧ r.2.desk.book.phase = c.desk.book.phase ∧
      ∀ j n, r.2.desk.book.status j n = .passed → c.desk.book.status j n = .passed) x :=
    ⟨.map _ (only_inner _), Stay.map (Stay.via (Stay.imp (adv_store X.matching z { c.func with entry := t }) fun r e =>
      ⟨ow, rfl, ⟨rfl, .rfl⟩, fun _ => ⟨rfl, e⟩, rfl, fun _ _ => id⟩) _)⟩
  have h := adv z c.func.entry
  cases z with
  | enter j i e offset =>
    refine agree_quiet R fine (.engine _) trivial ?_ ?_ <;> simp only [Copy.move] <;> split_ifs
    · exact (only_each _ fun a => (Only.forM (fun b => (only_ideal (by trivial) (by trivial) _).bind fun _ => by trivial) _).bind fun _ =>
        (only_ideal (by trivial) (by trivial) _).bind fun _ => .map _ (only_ideal (by rfl) (by trivial) _)).bind fun _ => trivial
    · exact (adv (.enter j i e offset) _).1
    · exact Stay.any _ fun _ => ⟨ow, rfl, ⟨rfl, .rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => id⟩
    · exact (adv (.enter j i e offset) _).2
  | _ => exact agree_quiet R fine (.engine _) trivial h.1 h.2

omit D E in
theorem put_other {ι : Type} {s₁ s₂ : Sort'} (h : s₂ ≠ s₁) (f : ι → F.Las s₁) (v : ι → (F.kind s₁).P) (y : ι → p.Party → (F.kind s₁).P) (l : List ι) (t : (F.setting C C').Store) :
    (l.foldl (fun t i => t.put s₁ (f i) (v i) (y i)) t) s₂ = t s₂ := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, Store.put]; split_ifs; exacts [update_of_ne h .., rfl]
omit D E in
theorem Rel.same (R : Rel k₀ ((m, (c, w), k), T) ((s, g), T')) {β : Type} (a : β) : Coupled (Goal k₀ m) 1 0
    (lawWith (ro law) (pure ((a, m), (c, w), k) : W F C C' _) T) (lawWith (ro law) (pure (a, s, g) : W F C C' _) T') :=
  Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
theorem agree_key (d) : Agree panel N X key k₀ (.key d) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  obtain rfl : s.base = c := R.base
  simp only [act, codeE, First.Copy.move]
  split_ifs with ky
  · exact R.same _
  obtain ⟨u₁, u₂, u₃, u₄⟩ := R.unkeyed ky
  have un {n} : s.more.named n = none := by_contra fun z => ky (R.keyed' ((R.boards.named n).2 z))
  have e : (after (Wire.First.look .tagKeys) : Code F C C' _).serve (serviceT N X key) ((s.base, w), k) =
      (·, (s.base, w), k) <$> call (R := YV F C C') (.inr .tagKeys) := by
    simp only [after, Wire.First.look, via_call, serve_call, serviceT, service]
  rw [serve_seq, e, bind_map_left, lawWith_call_seq, ro_some _ R.tables.keys, PMF.pure_bind, serve_seq, serve_batch, bind_map_left, common_eq, bind_map_left]
  simp only [bind_pure_comp, serveE_map, serve_map, extra, core, serve_call, serviceT, service, extraT, extraR, up, via_pure, map_pure, Functor.map_map]
  rw [lawWith_map, lawWith_map]
  refine coupled_both (couple panel N key (fun _ => {}) 0 (o := Quiet) (Inv := fun u => u.2.desk.named = g.desk.named)
    (P := fun r => r.2.toFront = { s.base.book { s.base.desk.book with key := r.1, keyed := True } with named := d.named.holds } ∧ r.2.name = s.base.name ∧
      r.2.func = { s.base.func with store := r.2.func.store } ∧ r.2.func.store .low = (fun _ => none) ∧ r.2.func.store .high = fun _ => none)
    ?_ ?_ (fun y u a b _ _ => quiet_admits a b _) (fun y a b u _ q _ i => leaves_imp (leaves_any _) fun r _ => (quiet_note q _ _ _ _ _).1.trans i)
    (u := (w, g)) R.sync rfl R.left) ?_
  · simp only [Copy.move, if_neg ky]; exact (only_ideal (by trivial) (by trivial) _).bind fun _ => trivial
  · simp only [Copy.move, if_neg ky]
    refine Stay.any _ fun r => ⟨rfl, rfl, ?_⟩
    dsimp only
    split_ifs
    · have t (k : Sort') (h : k ≠ .short ⟨16, by omega⟩) := (put_other h id (fun _ => 0)
        (fun i => F.short.pts.fill (F.short.slot i.1) C'.1 0 (d.short i)) univ.toList s.base.func.store).trans (congrFun u₄ k)
      exact ⟨rfl, t .low (by simp), t .high (by simp)⟩
    · exact ⟨rfl, congrFun u₄ _, congrFun u₄ _⟩
  rintro ⟨⟨⟨a, c'⟩, w'⟩, S⟩ ⟨_, S'⟩ ⟨⟨_, g'⟩, ⟨h₁, h₂, h₃, h₄, h₅⟩, sy, i, kp, rfl, rfl, td⟩
  refine ⟨rfl, fun _ => ⟨rfl, ?_⟩⟩
  dsimp only at h₁ h₂ h₃ h₄ h₅ i td sy kp ⊢
  have may : MayTag c'.toFront c'.func ↔ a.isSome := by
    rw [MayTag, h₁, h₄, h₅]
    exact ⟨fun h => Option.isSome_iff_ne_none.2 h.1, fun h => ⟨Option.isSome_iff_ne_none.1 h, u₂, fun _ => rfl, fun _ => rfl⟩⟩
  have B := R.boards
  have main (t) (k') (hk : a ≠ none → k' = tagKey C'.1 d.named.tagKey k₀) : Rel k₀ (({ m with more := { m.more with key := d.named } },
      ({ c' with func := { c'.func with store := t } }, w'), k'), S)
      (({ s with base := { c' with func := { c'.func with store := t } }, more := { s.more with key := d.named } }, g'), S') := by
    have rm : s.more = m.more := R.more
    refine ⟨rfl, by rw [rm], sy.vault, sy.noise, ⟨sy.book, sy.lead, sy.tested, kp.checked.trans B.checked, kp.answered.trans B.answered,
      kp.deposited.trans B.deposited, fun n o e => ?_, ⟨fun h e => (ky (B.key.1 h (i ▸ e)).1).elim, fun n h => (h un).elim⟩,
      fun n => ⟨?_, fun h => (h un).elim⟩, fun j n e => ?_⟩, ⟨(td.2.1 _).trans R.tables.keys, fun z h => ?_, fun l => ?_⟩, fun z => ?_, fun z => ?_,
      fun j n o e => ?_, fun j n e => (ky (R.keyed' (R.taken j n e).1)).elim, fun a j v q e => ?_, ?_⟩
    · rw [show c'.orders = [] from (congrArg Front.orders h₁).trans u₃] at e; cases e
    · rw [i, (B.named n).1, un]; rfl
    · exact ((B.passed j n (by rw [h₁] at e; exact e)).1 un).elim
    · rcases z with z | z
      · exact td.1 z
      · exact (td.2.2 z).trans ((R.tables.other _ h).trans (td.2.1 z).symm)
    · have t := R.tables.pads l
      dsimp only at t ⊢
      rw [td.2.1, td.2.2]
      rcases e : T (.inr (.pads l)) with _ | v
      · exact ⟨t.1.trans (by rw [e]; rfl), nofun⟩
      · exact (t.2 (by rw [e]; rfl) un).elim
    · exact (z (by rw [h₁]; trivial)).elim
    · exact ⟨by rw [h₁]; trivial, hk (by rw [h₁] at z; exact z)⟩
    · have := R.helps j n o e
      rw [h₃]; exact this
    · exact ((B.passed j a.1 (R.owned.phase j a _ _ (by rw [h₁] at e; exact e)).1.1).1 un).elim
    · change Owned C c'.toFront
      rw [h₁]; exact R.owned.same rfl rfl rfl rfl rfl rfl
  by_cases z : a.isSome
  · rw [if_pos (may.2 z), if_pos z]; exact main _ _ fun _ => rfl
  · rw [if_neg (mt may.1 z), if_neg z]; exact main c'.func.store k fun y => (z (Option.isSome_iff_ne_none.2 y)).elim
theorem _root_.MoulinCores.Run.firstSmall : FirstSmall := fun _ _ _ _ _ _ _ _ _ _ x _ _ _ _ h => by
  cases x with
  | hash z => exact agree_hash z
  | key d => exact agree_key d
  | draw j => exact agree_draw j
  | fail j n => exact agree_fail j n
  | engine z => exact agree_engine z
  | _ => exact h.elim

end MoulinCores.Run.Client
