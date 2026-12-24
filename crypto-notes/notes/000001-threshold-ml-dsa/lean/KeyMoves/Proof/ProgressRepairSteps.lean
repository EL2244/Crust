import KeyMoves.Proof.ProgressChance

/-! # A request, its answer and its filing on one table -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {t : Pos T → Val T} {st s s' : State T} {base : List (State T)}
  {p n j u : ℕ} {K : Com T} {G : Genesis T} {names : List T.Name} {q : Request T} {a : Answer T}

/-- The course on the table `t` has gone on from `base` to this state. -/
def Along (D : Design T) (C : Picks T) (t : Pos T → Val T) (base : List (State T)) (k : ℕ → T.V) (s : State T) : Prop :=
  ∃ tr, base <:+ s :: tr ∧ TraceOn D C k t (s :: tr)
theorem Along.attempt (hH : Injective D.H) (h : Along D C t base k s) (x : Act T) (hx : x.stops = none)
    (e : Leads (On t) (attempt s (step D C k x s)) s') : (Along D C t base k s' ∧ ∀ p, Kept p none s s') ∧
      ((val t (step D C k x s) = none ∧ s' = s) ∨ ∃ o, val t (step D C k x s) = some (o, s')) := by
  obtain ⟨tr, b, h⟩ := h
  obtain ⟨h', e⟩ := h.attempt x e
  refine ⟨⟨⟨_, b.trans (List.suffix_cons _ _), h'⟩, fun p => ?_⟩, e⟩
  rcases e with ⟨-, rfl⟩ | ⟨o, e⟩
  exacts [.refl, (Did.of_val e).kept hH h.trace ⟨by simp [hx], nofun⟩]
theorem Along.passes (hH : Injective D.H) (h : Along D C t base k s) (x : Act T) (hx : x.stops = none) {o s₁} (v : val t (step D C k x s) = some (o, s₁))
    (e : Leads (On t) (KeyMoves.attempt s (step D C k x s)) s') : s' = s₁ ∧ Along D C t base k s₁ ∧ ∀ p, Kept p none s s₁ := by
  obtain ⟨a, ⟨e, -⟩ | ⟨_, e⟩⟩ := h.attempt hH x hx e <;> cases v.symm.trans e
  exact ⟨rfl, a⟩

theorem val_ask (m : st.Member D p K u G) (ok : K.Ok D) (line : (K.line j).isSome) : val t (ask D st p K j names) =
    some ([], st.put p { (st.place p).keep [(K, j)] with
      asked := update (st.place p).asked (st.place p).count (some (⟨K, u, names, (p, (st.place p).count), (st.place p).toward p K j⟩, j)) }) := by
  simp only [ask, m.code, pure_bind, val_bind, val_guard, val_pure, if_pos (And.intro ok line), if_true, Option.bind_some]
/-- The answer that a place gives on the table `t`, if it sends cells. -/
def Local.answer (D : Design T) (t : Pos T → Val T) (x : Local T) (p : Place) (q : Request T) (g : ℕ) : Answer T :=
  let ct := x.toward p q.K q.asker
  ⟨x.rows.map fun y => (q.K, y.1, g), some ct, ((x.rows.filter (·.1 ∈ q.names)).filterMap fun y => y.2.row.map (y.1, ·)).map fun y =>
    (y.1, y.2.1 q.asker + (t (some ct.secret, D.H (.cellPad q p y.1 ct))).1, ⟨.prf ct.secret (D.H (.saltPad q p y.1 ct)), [saltOf D p y.2.2.rid q.K q.asker]⟩)⟩
theorem val_answer (m : st.Member D p q.K j G) (sends : q.Sends q.K j) : ∃ o, val t (answer D st p q) = some (o,
    ((st.put p ((st.place p).keep [(q.K, q.asker)])).wrap (((st.place p).answer D t p q G.key).cells.map (·.2.2))).tag D
      [(q.ct.open p, .answer q (some ((st.place p).toward p q.K q.asker).target) ((st.place p).answer D t p q G.key))]) := by
  simp only [answer, m.code, pure_bind, val_bind, val_guard, val_pure, if_pos sends, if_true, Option.bind_some]
  rw [val_mapM t _ _ _ fun y _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl]
  exact ⟨_, rfl⟩
/-- The cells that a place files from an answer. -/
def Answer.filed (D : Design T) (t : Pos T → Val T) (a : Answer T) (p : Place) (q : Request T) (ct : Ct T) : List (T.Name × Cell T × Option (Key T)) :=
  (a.cells.filter (·.1 ∈ q.names)).map fun y => (y.1, y.2.1 - (t (some (ct.open p), D.H (.cellPad q q.ct.target y.1 ct))).1,
    if y.2.2.stream = .prf (ct.open p) (D.H (.saltPad q q.ct.target y.1 ct)) then y.2.2.keys.head? else none)
theorem val_file {ct} (m : st.Member D p q.K u G) (asked : (st.place p).asked n = some (q, j)) (sent : a.ct = some ct)
    (tagged : st.Tagged D q.ct.secret (.answer q (some p) a)) (nodup : (a.claims.map (·.2.1)).Nodup) (own : ∀ y ∈ a.claims, y.1 = q.K)
    (wrapped : ∀ y ∈ a.cells, st.Wrapped D y.2.2) : val t (file D st p n a) = some ([], st.put p { st.place p with
      asked := update (st.place p).asked n none, claims := (st.place p).claims ++ a.claims.map fun y => (y.1, j, y.2)
      cells := fun name => update ((st.place p).cells name) j (((a.filed D t p q ct).lookup name).or ((st.place p).cells name j)) }) := by
  simp only [file, m.code, pure_bind, val_bind, val_guard, val_pure, val_some?, asked, sent, Option.map_some, if_pos (And.intro tagged (And.intro nodup (And.intro own wrapped))),
    if_true, Option.bind_some]
  rw [val_mapM t _ _ _ fun y _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl]
  rfl

section Lookups
variable {X Y Z : Type} [DecidableEq X] {l : List (X × Y)} {x : X}
theorem lookup_keep {P : X → Bool} (h : P x = true) : (l.filter fun y => P y.1).lookup x = l.lookup x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨b, c⟩ := b
    by_cases e : x = b
    · subst e; simp [h]
    · rw [List.filter_cons]; split <;> simp [List.lookup_cons, beq_false_of_ne e, ih]
theorem lookup_map_with (f : X × Y → Z) : (l.map fun y => (y.1, f y)).lookup x = (l.lookup x).map fun b => f (x, b) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨b, c⟩ := b
    by_cases e : x = b
    · subst e; simp
    · simp [List.lookup_cons, beq_false_of_ne e, ih]
theorem lookup_some_part {f : Y → Option Z} {b c} (h : l.lookup x = some b) (e : f b = some c) :
    (l.filterMap fun y => (f y.2).map (y.1, ·)).lookup x = some c := by
  induction l with
  | nil => cases h
  | cons d l ih =>
    obtain ⟨d, w⟩ := d
    by_cases e' : x = d
    · subst e'; obtain rfl : w = b := by simpa using h
      simp [e]
    · rw [List.lookup_cons, beq_false_of_ne e'] at h
      rw [List.filterMap_cons]; cases f w <;> simp [List.lookup_cons, beq_false_of_ne e', ih h]
end Lookups
/-- The pads cancel, so the asker files the cell of the holder's row with its salt. -/
theorem filed_cell {x : Local T} {g R v row sh} (to_ : (x.toward j q.K q.asker).target = p) (from_ : q.ct.target = j) (hR : R ∈ q.names)
    (e : x.rows.lookup R = some ⟨v, some (row, sh)⟩) :
    ((x.answer D t j q g).filed D t p q (x.toward j q.K q.asker)).lookup R = some (row q.asker, some (saltOf D j sh.rid q.K q.asker)) := by
  have keep {Y : Type} (l : List (T.Name × Y)) : (l.filter (·.1 ∈ q.names)).lookup R = l.lookup R :=
    lookup_keep (P := fun y => decide (y ∈ q.names)) (by simpa using hR)
  rw [Answer.filed, lookup_map_with, keep, Local.answer, lookup_map_with, lookup_some_part (f := Stored.row) ((keep _).trans e) rfl]
  simp [Ct.open, to_, from_]

end KeyMoves
