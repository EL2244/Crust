import KeyMoves.Proof.SetupFacts

/-! # What the simulator has named comes from states of the course -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (C : Picks T) (t : Pos T → Val T) (tr : List (State T))

def Pointed (name : T.Name) (y : ℕ → T.V) : Prop :=
  ∃ s ∈ tr, ∃ p K j G row, s.Member D p K j G ∧ (s.place p).rows.lookup name = some row ∧ y = namedPoints D C s K G row
def Seeded (su : T.Name) (z : Finset ℕ → Key T) : Prop := ∃ s ∈ tr, ∃ p x j, s.Admits D p su x j ∧ z = namedSeeds D s su x
def Pieced (kid : T.Name) (y : T.V × (Finset ℕ → T.V)) : Prop := ∃ s ∈ tr, ∃ p w x j z, (s.place p).works kid = some w ∧ s.Admits D p w.su x j ∧
  Seeded D tr w.su z ∧ y.1 = w.shift ∧
  ∀ X ∈ (D.forest x.K x.kind x.L).members, X ≠ C.star D x.K x.kind x.L → y.2 X = (t (some (z X), D.H (.seed w.su X w.use))).1.1
structure Named.From (nm : Named T) : Prop where
  points : ∀ name y, nm.points name = some y → Pointed D C tr name y
  seeds : ∀ su z, nm.seeds su = some z → Seeded D tr su z
  pieces : ∀ kid y, nm.pieces kid = some y → Pieced D C t tr kid y

variable {D C t tr} {k k₀ : ℕ → T.V} {tr' : List (State T)} {st s : State T} {nm : Named T} {p j : ℕ} {su : T.Name} {x x₀ : Setup T} {own : Bool}
theorem Seeded.mono {z} (h : Seeded D tr su z) (e : tr ⊆ tr') : Seeded D tr' su z := let ⟨s, a, b⟩ := h; ⟨s, e a, b⟩
theorem Named.From.mono (h : nm.From D C t tr) (e : tr ⊆ tr') : nm.From D C t tr' :=
  ⟨fun n y a => let ⟨s, a, b⟩ := h.points n y a; ⟨s, e a, b⟩, fun n y a => (h.seeds n y a).mono e,
    fun n y a => let ⟨s, a, p, w, x, j, z, b, c, d, f⟩ := h.pieces n y a; ⟨s, e a, p, w, x, j, z, b, c, d.mono e, f⟩⟩
theorem from_getD {α : Type} {P : α → Prop} {o : Option α} {d : α} (h : ∀ y, o = some y → P y) (hd : P d) : P (o.getD d) := by
  cases o
  exacts [hd, h _ rfl]
theorem from_update {ι α : Type} [DecidableEq ι] {P : ι → α → Prop} {f : ι → Option α} {i : ι} {v : α} (h : ∀ i y, f i = some y → P i y) (hv : P i v) :
    ∀ i' y, update f i (some v) i' = some y → P i' y := fun i' y e => by
  rw [update_apply] at e; split at e
  · cases e; subst i'; exact hv
  · exact h _ _ e
theorem Named.From.seeded (h : nm.From D C t tr) (hs : st ∈ tr) (a : st.Admits D p su x j) : Seeded D tr su ((nm.seeds su).getD (namedSeeds D st su x)) :=
  from_getD (h.seeds su) ⟨st, hs, p, x, j, a, rfl⟩
theorem lookup_map_self {α β : Type} [DecidableEq α] {l : List α} (f : α → β) {a : α} (h : a ∈ l) : (l.map fun i => (i, f i)).lookup a = some (f a) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases e : a = b
    · subst e; simp
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih (by simpa [e] using h)
/-- The pieces that the simulator names for a working key. -/
def namedPieces (D : Design T) (C : Picks T) (t : Pos T → Val T) (w : Work T) (x : Setup T) (y : Layout) (z : Finset ℕ → Key T) (X : Finset ℕ) : T.V :=
  (((y.members.filter (· ≠ C.star D x.K x.kind x.L)).map fun X => (X, (t (some (z X), D.H (.seed w.su X w.use))).1.1)).lookup X).getD 0
theorem Named.From.pieced (h : nm.From D C t tr) (hs : st ∈ tr) {kid w} (e : (st.place p).works kid = some w) (a : st.Admits D p w.su x j) :
    Pieced D C t tr kid ((nm.pieces kid).getD (w.shift, namedPieces D C t w x (D.forest x.K x.kind x.L) ((nm.seeds w.su).getD (namedSeeds D st w.su x)))) :=
  from_getD (h.pieces kid) ⟨st, hs, p, w, x, j, _, e, a, h.seeded hs a, rfl, fun X hX ne => by
    simp only [namedPieces]; rw [lookup_map_self _ (List.mem_filter.2 ⟨hX, by simpa using ne⟩)]; rfl⟩

theorem val_piece (p kid U) : val t (idealStep D C k (.piece p kid U) (st, nm)) = (val t (st.member D p)).bind fun m => ((st.place p).works kid).bind fun w =>
    (val t (st.seed D p w.su U)).bind fun y =>
      let z := (nm.seeds w.su).getD (namedSeeds D st w.su y.1); let v := (nm.pieces kid).getD (w.shift, namedPieces D C t w y.1 y.2 z)
      let star := C.star D y.1.K y.1.kind y.1.L
      some ([ofVec v.1, ofVec (if U = star then k m.2.2.key - v.1 - ((y.2.members.filter (· ≠ star)).map v.2).sum else v.2 U)], st,
        { nm with seeds := update nm.seeds w.su (some z), pieces := update nm.pieces kid (some v) }) := by
  simp only [idealStep, val_bind, val_some?]
  refine Option.bind_congr fun m _ => Option.bind_congr fun w _ => Option.bind_congr fun y e => ?_
  obtain ⟨x, y⟩ := y
  rw [val_mapM t _ _ (fun X => (X, (t (some ((nm.seeds w.su).getD (namedSeeds D st w.su x) X), D.H (.seed w.su X w.use))).1.1)) fun _ _ => by simp]
  rfl
theorem Named.From.step (h : nm.From D C t tr) (hs : st ∈ tr) {a r} (e : val t (midStep D C k k₀ own a (st, nm)) = some r) : r.2.2.From D C t tr := by
  cases a
  case point p name =>
    simp only [midStep, idealStep, val_bind, val_some?, val_pure, Option.bind_eq_some_iff] at e
    obtain ⟨⟨K, j, G⟩, a, row, b, ⟨⟩⟩ := e
    exact ⟨from_update h.points (from_getD (h.points _) ⟨st, hs, p, K, j, G, row, (Can.of_val a).member, b, rfl⟩), h.seeds, h.pieces⟩
  case piece p kid U =>
    simp only [midStep, val_piece, Option.bind_eq_some_iff] at e
    obtain ⟨m, -, w, a, y, b, c⟩ := e
    obtain ⟨j, b, f, -⟩ := (Can.of_val b).seed
    rw [f] at c; cases c
    exact ⟨h.points, from_update h.seeds (h.seeded hs b), from_update h.pieces (h.pieced hs a b)⟩
  case stream p su U use =>
    have : ∃ y, val t (st.seed D p su U) = some y ∧ r.2.2 = { nm with seeds := update nm.seeds su (some ((nm.seeds su).getD (namedSeeds D st su y.1))) } := by
      cases own <;> cases use <;> simp only [midStep, idealStep, val_bind, val_pure, val_ite, val_read, val_readOwn, Option.bind_eq_some_iff,
        Bool.false_eq_true, if_true, if_false, Option.bind_some] at e <;> obtain ⟨y, a, -, -, e⟩ := e <;> refine ⟨y, a, ?_⟩ <;>
        first | (cases e; rfl) | (split at e <;> cases e <;> rfl)
    obtain ⟨y, a, b⟩ := this
    obtain ⟨j, a, -⟩ := (Can.of_val a).seed
    exact b ▸ ⟨h.points, from_update h.seeds (h.seeded hs a), h.pieces⟩
  case link p su l n =>
    cases own <;> simp only [midStep, idealStep, val_bind, val_map, Option.bind_eq_some_iff, Option.map_eq_some_iff, Bool.false_eq_true,
      if_true, if_false] at e
    · obtain ⟨_, -, rfl⟩ := e; exact h
    · obtain ⟨_, -, _, -, e⟩ := e
      split at e <;> simp only [val_bind, val_read, val_readOwn, val_pure, Option.bind_some, Option.some.injEq] at e <;> subst e <;> exact h
  all_goals
    simp only [midStep, val_map, Option.map_eq_some_iff] at e
    obtain ⟨_, -, rfl⟩ := e; exact h
theorem after_mem (D : Design T) (C : Picks T) (k : ℕ → T.V) (t) (xs : List (Act T)) : after D C k t xs ∈ states D C k t xs := by
  cases xs <;> exact List.mem_cons_self
theorem named_from (xs : List (Act T)) : (stateAfter (mid D C k k₀ own) ({}, {}) t xs).2.From D C t (states D C k₀ t xs) := by
  induction xs with
  | nil => exact ⟨nofun, nofun, nofun⟩
  | cons a xs ih =>
    have hs := stateAfter_mid D C k k₀ own t xs ▸ after_mem D C k₀ t xs
    refine Named.From.mono (tr := states D C k₀ t xs) ?_ (List.subset_cons_self _ _)
    rw [stateAfter]
    generalize stateAfter (mid D C k k₀ own) ({}, {}) t xs = z at ih hs
    rw [mid, tabVal_host t _ (plain_midStep ..)]
    rcases e : val t (midStep D C k k₀ own a z) with _ | r
    exacts [ih, ih.step hs e]

/-- All that have admitted a name hold what was named for it. -/
theorem Trace.agreed_at (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (a : s.Admits D p su x j) : ∃ x₀ pair, Agreed D st tr su x₀ pair :=
  h.agreed hH ((h.earlier hH hs).admitted (h.admitted hs a.setup a.admitted))
theorem Agreed.at {pair} (g : Agreed D st tr su x₀ pair) (hs : s ∈ st :: tr) (a : s.Admits D p su x j) : x.K = x₀.K ∧ x.kind = x₀.kind ∧ x.L = x₀.L ∧
    j ∈ x₀.L \ x₀.K.bad D ∧ (∀ U ∈ (D.forest x₀.K x₀.kind x₀.L).family, j ∉ U → x.node U = x₀.node U) ∧
    ∀ l ∈ (x₀.L \ x₀.K.bad D).erase j, x.pair l = pair (min j l) (max j l) :=
  let ⟨K, b⟩ := a.sits; (g.holds s hs p x K j a.setup b.seat).2
theorem Agreed.seeded {pair z} (g : Agreed D st tr su x₀ pair) (h : Trace D C k (st :: tr)) (hz : Seeded D (st :: tr) su z) :
    ∀ U ∈ (D.forest x₀.K x₀.kind x₀.L).family, z U = x₀.node U := by
  obtain ⟨s, hs, p, x, j, a, rfl⟩ := hz
  obtain ⟨b, -, c, -⟩ := g.at hs a
  exact g.named s hs (h.admitted hs a.setup a.admitted) x b c

end KeyMoves
