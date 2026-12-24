import KeyMoves.Bytes.Proof.RepairKit

/-! # The cells and salts in an answer -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u v : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p d j : ℕ} {q q' : Request (On T)} {K : Com (On T)}
abbrev Given (T : Sorts) := ℕ × (ℕ → Cell (On T)) × Sheet (On T)
/-- The rows that a place gives for a request. -/
def given (x : Local (On T)) (q : Request (On T)) : List (Given T) := (x.rows.filter (·.1 ∈ q.names)).filterMap fun y => y.2.row.map (y.1, ·)
def saltWrap (D : Design (On T)) (p : Place) (q : Request (On T)) (ct : Ct (On T)) (name rid : ℕ) : Wrap (On T) :=
  ⟨.prf ct.secret (D.H (.saltPad q p name ct)), [KeyMoves.saltOf D p rid q.K q.asker]⟩
theorem mem_given {x : Local (On T)} {y} (h : y ∈ given x q) : ∃ a, (y.1, ⟨a, some y.2⟩) ∈ x.rows := by
  obtain ⟨⟨n, a, r⟩, m, e⟩ := List.mem_filterMap.1 h
  obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨a, (List.mem_filter.1 m).1⟩
theorem cover_one (x y : Key (On T)) : cover (F := F) x [y] = (fun a => [Bytes.xor y (.own a)]) <$> str (.pad (bits x) 0) := by simp [cover]
theorem rel_right {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {y} (m : y ∈ l') : ∃ x, R x y := by
  induction h with
  | nil => cases m
  | cons r _ ih => exact (List.mem_cons.1 m).elim (fun e => ⟨_, e ▸ r⟩) ih
namespace Case
theorem given_rel {x x'} (h : X.Local b p x x') (names : ∀ d n, X.Name b d n → (d ∈ q.names ↔ n ∈ q'.names)) :
    List.Forall₂ (fun y y' => X.Name b y.1 y'.1 ∧ y'.2.1 = y.2.1 ∧ X.Name b y.2.2.rid y'.2.2.rid) (given x q) (given x' q') := by
  unfold given
  have := h.rows
  generalize x.rows = l, x'.rows = l' at this
  induction this with
  | nil => exact .nil
  | @cons y y' _ _ r _ ih =>
    simp only [List.filter_cons, names _ _ r.1]
    split
    · obtain ⟨_, _, o⟩ := y; obtain ⟨_, _, o'⟩ := y'
      obtain ⟨a, -, c⟩ := r
      cases c with
      | none => exact ih
      | some c => exact .cons ⟨a, c.1, fun e l f => congrArg Sheet.rid (c.2 e l f)⟩ ih
    · exact ih
theorem rows_same {α : Type} {x x'} (h : X.Local b p x x') (f : X.Fine b) (g : ℕ → ℕ → α) : (x.rows.map fun y => b.name X.G y.1) = x'.rows.map (·.1) ∧
    (x.rows.filterMap fun y => y.2.row.map fun z => g (b.name X.G y.1) (b.name X.G z.2.rid)) = x'.rows.filterMap fun y => y.2.row.map fun z => g y.1 z.2.rid := by
  have := h.rows
  generalize x.rows = l, x'.rows = l' at this
  induction this with
  | nil => exact ⟨rfl, rfl⟩
  | @cons y y' _ _ r _ ih =>
    obtain ⟨_, _, o⟩ := y; obtain ⟨_, _, o'⟩ := y'
    obtain ⟨a, -, c⟩ := r
    replace a : b.name X.G _ = _ := a b le_rfl f
    simp only [List.map_cons, List.filterMap_cons, ih, a, true_and]
    cases c with
    | none => rfl
    | some c => simp only [Option.map_some, ← c.2 b le_rfl f]; rfl
/-- One stream carries one salt. -/
theorem salt_one (h : Trace X.G.D C k (s' :: tr)) {ct n a row sh w} (m : (n, ⟨a, some (row, sh)⟩) ∈ (s'.place p).rows)
    (hw : w ∈ s'.logs.wraps ∨ ∃ n a row sh, (n, ⟨a, some (row, sh)⟩) ∈ (s'.place p).rows ∧ w = saltWrap X.G.D p q' ct n sh.rid)
    (e : w.stream = (saltWrap X.G.D p q' ct n sh.rid).stream) : w = saltWrap X.G.D p q' ct n sh.rid := by
  obtain ⟨rfl, -⟩ := h.row_passed X.G.H_inj m
  rcases hw with hw | ⟨_, _, _, _, m', rfl⟩
  · rcases h.wrap_from X.G.H_inj hw with ⟨⟨_, _, _, _, a⟩, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩
    · simp [a, saltWrap, X.G.H_inj.eq_iff] at e
    · simp only [saltWrap, Scene.D_H, KeyMoves.Key.prf.injEq, X.G.H_inj.eq_iff, KeyMoves.Word.saltPad.injEq, KeyMoves.Word.sheet.injEq] at e
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨rfl, -⟩ := h.row_passed X.G.H_inj m'
    simp only [saltWrap, Scene.D_H, true_and, KeyMoves.Key.prf.injEq, X.G.H_inj.eq_iff, KeyMoves.Word.saltPad.injEq, KeyMoves.Word.sheet.injEq, and_true] at e
    rw [e]
/-- The terms that an answer names. -/
def Sends (X : Case F) (s' : State (On T)) (p : Place) (q' : Request (On T)) (σ : Term T) : Prop := let ct := (s'.place p).toward p q'.K q'.asker
  (∃ j, (s'.place p).seat = some (q'.K, j) ∧ q'.Sends q'.K j) ∧ (σ = .cap ct.secret ∨ σ = .sec ct.secret ∨ ∃ y ∈ given (s'.place p) q',
    σ = .cover (saltWrap X.G.D p q' ct y.1 y.2.2.rid).stream 0 (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker))
/-- The bytes of a salt under its stream. -/
def saltSent (X : Case F) (b : Book F) (p : Place) (q' : Request (On T)) (ct : Ct (On T)) (y : Given T) : ℕ :=
  X.sent b (saltWrap X.G.D p q' ct y.1 y.2.2.rid).stream (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker) 0
theorem cells_gives (h : X.Base C k u s s' tr) (hq : X.Stays u.book (·.request X.G q) q') (m : u.mode = modeOf X.G s (.answer p q) u.book) (sits : X.Sits s s' p q.K j)
    (sends : q'.Sends q'.K j) (n : X.Next (fun σ => X.Calm s' tr σ ∨ X.Sends s' p q' σ) u v) {ct} (hct : ct = (s'.place p).toward p q'.K q'.asker)
    (has : v.book.Has (.cap ct.secret)) : X.Gives (fun σ => X.Calm s' tr σ ∨ X.Sends s' p q' σ) v ((given (s.place p) q).mapM fun y => do
      let pad ← Bytes.value (.own (X.secret ct.secret)) (.cellPad q (X.G.P.ek p) y.1 ⟨0, .own (X.str (.cap ct.secret))⟩)
      pure (y.1, y.2.1 q.asker + pad.1, (⟨.own 0, ← cover (← prf (.own (X.secret ct.secret)) (.saltPad q (X.G.P.ek p) y.1 ⟨0, .own (X.str (.cap ct.secret))⟩))
        [← saltOf p y.2.2.rid q.K q.asker]⟩ : Wrap (On T))))
      ((given (s'.place p) q').map fun y => (X.dig y.1, y.2.1 q'.asker + (X.t (some ct.secret, X.G.H (.cellPad q' p y.1 ct))).1, ⟨.own 0, [.own (X.saltSent u.book p q' ct y)]⟩))
      fun b => ∀ y ∈ given (s'.place p) q', b.Has (.key (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker)) ∧ let w := saltWrap X.G.D p q' ct y.1 y.2.2.rid
        u.book.Has (.pad w.stream 0) ∨ b.Has (.cover w.stream 0 (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker)) := by
  obtain ⟨eK, ea, -, names⟩ := request_parts hq h.fine
  have loc := h.rel.place p
  have line : q.K.line j = some (X.G.P.ek p, X.G.P.vk p) := (X.G.line_iff sits.lt).1 (h.trace.seat_ok List.mem_cons_self sits.seat').2.1
  have ek := X.G.ekIn_ek sits.lt (Scene.mem_of_line line)
  have form : ct = ⟨((q'.K.line q'.asker).getD (0, 0)).1, .kept p q'.K q'.asker _⟩ := hct
  have hc : X.Stays v.book (·.ct X.G ⟨0, .own (X.str (.cap ct.secret))⟩) ct := by rw [form] at has ⊢; exact stays_ct has n.wf.fit
  have recv : X.G.recv q'.K q'.asker ct = ct.secret := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 sends.2
    exact X.G.recv_own ⟨x, hx, by rw [form, hx]; rfl⟩
  have plain : u.mode.plain = plainOf ((s'.place p).rows.filterMap fun y => y.2.row.map fun z => saltWrap X.G.D p q' ct y.1 z.2.rid) := by
    rw [← (rows_same loc h.fine (saltWrap X.G.D p q' ct)).2, m, form]
    simp only [modeOf, saltWrap, eK, ea, loc.kept, loc.count, (hq _ le_rfl h.fine : u.book.request X.G q = q'), Scene.D_H]
  refine Gives.mapM₂ (given_rel loc names) (fun y => .and (.has _) fun _ _ l a => a.imp_right (·.up l)) fun u₁ n₁ y y' my ⟨name, row, rid⟩ => ?_
  obtain ⟨a, mem⟩ := mem_given my
  have le := n.le.trans n₁.le
  have under {w} {c} (l : v.book ≤ c) (e : X.G.aim (X.G.H w) = some (X.G.recv q'.K q'.asker ct)) : X.Under c (.own (X.secret ct.secret)) w ct.secret :=
    under_base ((stays_base has n.wf.fit).up l) (recv ▸ e)
  refine (value_gives (w' := .cellPad q' p y'.1 ct) (fun c l f => by
    simp only [Book.word, ek, hq c (le.trans l) f, name c (le.trans l) f, hc c (n₁.le.trans l) f]) (under n₁.le (by simp [Scene.aim]))).bind fun u₂ n₂ _ => ?_
  replace n₁ := n₁.trans n₂; replace le := n.le.trans n₁.le
  refine (prf_gives (w' := .saltPad q' p y'.1 ct) (fun c l f => by
    simp only [Book.word, ek, hq c (le.trans l) f, name c (le.trans l) f, hc c (n₁.le.trans l) f]) (under n₁.le (by simp [Scene.aim]))).bind fun u₃ n₃ st => ?_
  refine (saltOf_gives (rid.up (le.trans n₃.le))).bind fun u₄ n₄ salt => ?_
  have n' := n.trans (n₁.trans (n₃.trans n₄))
  rw [← eK, ← ea] at salt ⊢
  have old {σ} (pr : Prompt σ) (a : u₄.book.Has σ) : u.book.Has σ ∨ X.Sends s' p q' σ := (n'.new σ a).imp_right fun c => c.resolve_left fun c => c.2.1 pr
  have pad : u₄.book.Has (.pad (saltWrap X.G.D p q' ct y'.1 y'.2.2.rid).stream 0) ↔ u.book.Has (.pad (saltWrap X.G.D p q' ct y'.1 y'.2.2.rid).stream 0) :=
    ⟨fun a => (old (σ := .pad _ _) trivial a).resolve_right (by simp [Sends]), (·.up n'.le)⟩
  have nm : y'.1 = X.G.H (.sheet y'.2.2) := (h.trace.row_passed X.G.H_inj mem).1
  have one {w} (hw) e := salt_one (q' := q') (ct := ct) (w := w) h.trace mem hw e
  rw [cover_one, bind_map_left]
  refine (pad_send (key_of (st.1.up n₄.le) n₄.wf.fit) ?_ (key_of salt n₄.wf.fit) (X.raw _).str.2 (fun x' c => ?_) (.inr ⟨⟨j, eK ▸ sits.seat', sends⟩,
    .inr (.inr ⟨y', my, hct ▸ rfl⟩)⟩)).bind fun u₅ n₅ c => (Gives.pure ⟨salt.up n₅.le, c.imp_left pad.1⟩).eq ?_
  · rw [n'.mode, plain]
    refine plainOf_mem (w := saltWrap X.G.D p q' ct y'.1 y'.2.2.rid) (List.mem_filterMap.2 ⟨_, mem, rfl⟩) (fun w mw e => one (.inr ?_) e) 0
    obtain ⟨⟨n, a, o⟩, m₁, e₁⟩ := List.mem_filterMap.1 mw
    obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.1 e₁
    exact ⟨n, a, z.1, z.2, m₁, rfl⟩
  · rcases old (σ := .cover _ _ _) trivial c with c | ⟨-, c | c | ⟨z, mz, c⟩⟩
    · obtain ⟨w, mw, e, e'⟩ := h.sound _ c
      rw [one (.inl mw) e] at e'; exact (Option.some.inj e').symm
    · cases c
    · cases c
    · obtain ⟨a, mz⟩ := mem_given mz
      obtain ⟨e, -, rfl⟩ := Term.cover.inj c
      exact List.head_eq_of_cons_eq (congrArg Wrap.keys (one (.inr ⟨_, a, _, _, mz, rfl⟩) (hct ▸ e.symm)))
  · have : y.1 = X.dig y'.1 := by rw [nm, dig_H]; exact (h.fine.name_eq.1 ((name _ le_rfl h.fine).trans nm)).2
    have flip (a c : ℕ) : a ^^^ (c ^^^ a) = c := by rw [Nat.xor_comm c, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this, row]
    simp only [Bytes.xor, Bytes.bits, saltSent, sent, saltWrap, Scene.D_H] at pad ⊢
    simp only [pad]
    exact congrArg (fun z => (_, _, (⟨_, [.own z]⟩ : Wrap (On T)))) (flip ..)
/-- The cells of an answer in the word under its tag. -/
def worded (X : Case F) (b : Book F) (p : Place) (q' : Request (On T)) (ct : Ct (On T)) (c : Given T → Cell (On T)) (y : Given T) : ℕ × Cell (On T) × Wrap (On T) :=
  (y.1, c y, Tr.worded (X.G.host q'.K q'.asker).isSome (saltWrap X.G.D p q' ct y.1 y.2.2.rid) [X.saltSent b p q' ct y])
theorem answer_form {s₁ : State (On T)} {e : Desk F} {L : List (Given T)} {ct t cl o key old} {c : Given T → Cell (On T)} (f : X.Fine v.book) (le : u.book ≤ v.book)
    (f₁ : X.Fine u.book) (hc : X.Stays u.book (·.ct X.G ⟨0, .own d⟩) q'.ct) (hp : p < F.n) (seen : ∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ)
    (tags : s₁.logs.tags = old ++ [(key, X.G.H (.answer q' t ⟨cl, o, L.map fun y => (y.1, c y, saltWrap X.G.D p q' ct y.1 y.2.2.rid)⟩))])
    (late : ∀ x j, v.book.Has (.pad x j) → u.book.Has (.pad x j)) (cells : ∀ y ∈ L, let w := saltWrap X.G.D p q' ct y.1 y.2.2.rid; w ∈ s₁.logs.wraps ∧
      ∀ z ∈ w.keys.zipIdx, if u.book.Has (.pad w.stream z.2) then s₁.Knows X.G.D w.stream ∧ ∃ k, X.Key v.book k z.1 else v.book.Has (.cover w.stream z.2 z.1))
    (cap : ∀ z ∈ o, v.book.Has (.cap z.secret)) {σ} (hσ : σ = Term.mac (X.tagKey (q'.ct.open p))
      (X.G.H (.answer q' (t.map fun e => X.G.ekOf (X.G.ekBack e)) ⟨cl, o, L.map (X.worded u.book p q' ct c)⟩))) (mac : v.book.Has σ) (op : X.Open s₁ σ) :
    X.Says C i v.book s₁ e (Tr.form X.G s'.veil s₁.veil (.answer p q')) fun l e' =>
      l = X.str σ :: (o.toList.map fun z => X.str (.cap z.secret)) ++ L.map (X.saltSent u.book p q' ct) ∧ (∀ z ∈ o, e'.book.Has (.cap z.secret)) ∧ ∀ y ∈ L,
        let σ := Term.cover (saltWrap X.G.D p q' ct y.1 y.2.2.rid).stream 0 (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker); v.book.Has σ → e'.book.Has σ := by
  simp only [Tr.form, veil_logs, tags, List.getLast?_concat, Option.bind_some, Scene.word_H, Option.elim, List.mapM_map]
  refine (Says.mapM (j := fun y => [X.saltSent u.book p q' ct y]) (Q := fun (y : Given T) b =>
    let σ := Term.cover (saltWrap X.G.D p q' ct y.1 y.2.2.rid).stream 0 (KeyMoves.saltOf X.G.D p y.2.2.rid q'.K q'.asker); v.book.Has σ → b.Has σ) (fun _ _ _ l a c => (a c).up l) fun e₁ l₁ y my =>
    (Says.bytes f le (cells y my).1 (fun _ a => (seen _ a trivial).up l₁) (late _) (cells y my).2).mono fun _ _ _ a => ⟨a.1, a.2 (_, 0) (List.mem_singleton_self _)⟩).bind
    fun _ e₁ l₁ ⟨a, sent⟩ => ?_
  subst a
  refine (says_macKey f le f₁ hc hp fun σ a c => (seen σ a c).up l₁).bind fun _ e₂ l₂ a => ?_
  subst a
  rw [List.zip_map', List.map_map]
  refine (Says.get f (hσ ▸ mac) (hσ ▸ op) fun _ h => by cases h).bind fun _ e₃ l₃ a => (Says.mapM (Q := fun (z : Ct (On T)) b => b.Has (.cap z.secret)) (fun _ => .has _) fun _ _ z m =>
    Says.get f (cap z (by simpa using m)) trivial nofun).bind fun _ e₄ l₄ a' => .pure fun e₅ l₅ => ⟨?_, fun z m => (a'.2 z (by simpa using m)).up l₅,
      fun y m c => (sent y m c).up (l₂.trans (l₃.trans (l₄.trans l₅)))⟩
  rw [a.1, a'.1, hσ, ← List.flatMap_def, ← List.map_eq_flatMap]; rfl
end Case

end KeyMoves.Bytes
