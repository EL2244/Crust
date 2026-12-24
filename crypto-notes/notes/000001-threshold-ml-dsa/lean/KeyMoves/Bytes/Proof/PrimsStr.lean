import KeyMoves.Bytes.Proof.PrimsPut

/-! # Calls for strings -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {b : Book F} {σ : Term T} {S : Term T → Prop} {u : Store F} {o : Ora T} {k k' x y : KeyMoves.Key (On T)} {i : ℕ}
/-- The terms of calls for strings. -/
def Stringy : Term T → Prop | .cap _ | .sec _ | .priv _ | .sig .. | .spare _ => False | _ => True
theorem term_stringy (b : Book F) (o : Ora T) : Stringy (b.term X.G o) := by
  cases o <;> simp only [Book.term] <;> (repeat' split) <;> trivial
theorem Stringy.str (h : Stringy σ) : X.str σ = (X.raw σ).str := by cases σ <;> first | rfl | exact h.elim
theorem Stringy.called (h : Stringy σ) : X.Called u σ ↔ ∃ o, (u.strs o).isSome ∧ X.Stays u.book (·.term X.G o) σ := by cases σ <;> first | rfl | exact h.elim
theorem str_old (now : u.book.term X.G o = σ) (h : u.book.Has σ) :
    X.Gives S u (Bytes.str o) (flip (X.raw σ).str (X.offset σ)).val fun b => b.Has σ := by
  refine Gives.map (j := fun a : Fin (2 ^ F.bits) => a.val) (gives_ask (c := .str o) fun w f => ?_)
  obtain ⟨o', a, c⟩ := (now ▸ term_stringy u.book o : Stringy σ).called.1 (w.called h)
  cases f.term_inj ((c _ le_rfl f).trans now.symm)
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨τ, c', -, rfl⟩ := w.str e
  cases c'.unique c f
  exact ⟨u, by simp only [once, Store.answer, e]; rfl, fun _ => ⟨w, .refl, rfl, h⟩⟩
theorem str_new (new : ¬ u.book.Has σ) (st : Stringy σ) (old : ∀ a, u.strs o ≠ some a) (term : u.term X.G o = (σ, X.offset σ)) (s : S σ)
    (fit : X.Fit (X.put u.book σ (u.seals X.G o))) (later : X.Stays (X.put u.book σ (u.seals X.G o)) (·.term X.G o) σ)
    (sealing : ∀ y ∈ u.seals X.G o, u.mode.sealing = true ∧ σ = .seal y.1) :
    X.Gives S u (Bytes.str o) (flip (X.raw σ).str (X.offset σ)).val fun b => b.Has σ ∧ ∀ y ∈ u.seals X.G o, y ∈ b.sealed := by
  refine Gives.map (j := fun a : Fin (2 ^ F.bits) => a.val) (gives_ask (c := .str o) fun w f => ?_)
  have e : u.strs o = none := Option.eq_none_iff_forall_ne_some.2 old
  have le : u.book ≤ X.put u.book σ (u.seals X.G o) := le_put w.fit
  refine ⟨{ u with book := X.put u.book σ (u.seals X.G o), named := σ :: u.named, strs := update u.strs o (some (flip (X.raw σ).str (X.offset σ))) }, ?_,
    fun _ => ⟨w.extend ⟨le, fun _ => isSome_update, fun _ => id, fun _ => id, fun _ _ => id⟩ fit (named_put w) (fun τ h => ?_) (fun o' a h => ?_)
      (fun _ _ => .inl) (fun _ => .inl) (fun _ _ _ _ _ => .inl) fun _ _ => .inl, ⟨le, fun τ h => ?_, rfl, fun _ _ => id, fun _ _ => .inl, fun k h => ?_, fun y m => ?_⟩,
      rfl, has_put.2 (.inl rfl), fun y m => List.mem_append_right _ m⟩⟩
  · simp only [once, Store.answer, e, solve_map, fresh_eq, term, if_neg new]; rfl
  · rcases has_put.1 h with rfl | h
    exacts [.inr (st.called.2 ⟨o, by simp, later⟩), .inl h]
  · exact (of_update h).imp_right fun ⟨c, d⟩ => ⟨σ, c ▸ later, has_put.2 (.inl rfl), d⟩
  · exact (has_put.1 h).symm.imp_right fun c : τ = σ => c ▸ s
  · exact .inl ((has_put.1 h).resolve_left fun c => by subst c; exact st)
  · exact (List.mem_append.1 m).imp_right fun m => ⟨(sealing y m).1, (sealing y m).2 ▸ s⟩
/-- A call that was made before has its term in the book. -/
theorem Wf.had (w : X.Wf u) (f : X.Fine u.book) {a} (h : u.strs o = some a) : u.book.Has (u.book.term X.G o) := by
  obtain ⟨τ, c, d, -⟩ := w.str h
  obtain rfl : u.book.term X.G o = τ := c _ le_rfl f
  exact d
theorem term_shaped (f : X.Fine b) (o : Ora T) (c : ∀ k i x, b.term X.G o ≠ .cover k i x) : X.Shaped (X.put b (b.term X.G o) []) (b.term X.G o) := by
  cases o <;> simp only [Book.term] at c ⊢
  case key | mark | print => exact f.key_simple
  case cell =>
    split
    · exact f.key_simple
    · next h => exact ⟨f.key_simple, by simpa [put] using h⟩
  case pad =>
    split
    · next h => exact (c _ _ _ (dif_pos h)).elim
    · trivial
  case own =>
    split
    · next h => exact h.2
    · (repeat' split) <;> trivial
  all_goals (repeat' split) <;> trivial
theorem offset_zero (c : ∀ k i x, σ ≠ .cover k i x) : X.offset σ = 0 := by cases σ <;> first | rfl | exact (c _ _ _ rfl).elim

/-- A call that the mode does not touch, or that was made before. -/
theorem str_gives {o σ} (now : u.book.term X.G o = σ) (later : ∀ b, u.book ≤ b → X.Fine b → b.Has σ → b.term X.G o = σ)
    (mode : u.book.Has σ ∨ (u.term X.G o = (σ, 0) ∧ u.seals X.G o = [] ∧ S σ)) (c : ∀ k i x, σ ≠ .cover k i x) :
    X.Gives S u (Bytes.str o) (X.str σ) (·.Has σ) := .intro fun w f => by
  have st : Stringy σ := now ▸ term_stringy u.book o
  have val : (flip (X.raw σ).str (X.offset σ)).val = X.str σ := by rw [offset_zero c, flip_zero, st.str]
  by_cases h : u.book.Has σ
  · exact (str_old now h).eq val
  obtain ⟨term, seals, s⟩ := mode.resolve_left h
  refine ((str_new h st (fun a e => h (now ▸ w.had f e)) (by rw [term, offset_zero c]) s ?_ ?_ (by simp [seals])).mono fun _ _ q => q.1).eq val <;> rw [seals]
  · subst now
    refine w.fit.put h (term_shaped f o c) (fun k i x e m => ?_) (fun k i x _ e => (c k i x e).elim) nofun
    cases o <;> simp only [Book.term] at e <;> (repeat' split at e) <;> try cases e
    next a => exact a ⟨x, m⟩
  · exact fun b le g => later b ((le_put w.fit).trans le) g ((has_put.2 (.inl rfl)).up le)
theorem stays_gives {o σ} (h : X.Stays u.book (·.term X.G o) σ) (term : u.term X.G o = (u.book.term X.G o, 0)) (seals : u.seals X.G o = []) (s : S σ)
    (c : ∀ k i x, σ ≠ .cover k i x) : X.Gives S u (Bytes.str o) (X.str σ) (·.Has σ) := .intro fun _ f =>
  have e : u.book.term X.G o = σ := h _ le_rfl f
  str_gives e (fun b le g _ => h b le g) (.inr ⟨e ▸ term, seals, s⟩) c
theorem order_gives {w w'} (h : X.Word u.book w w') (s : S (.hash w')) : X.Gives S u (hash w) (X.str (.hash w')) (·.Has (.hash w')) :=
  stays_gives (fun b le g => congrArg Term.hash (h b le g)) rfl rfl s nofun
theorem term_pad (g : X.Fine b) (h : b.key X.G (Bytes.bits k) = k') (e : b.Has (.pad k' i)) : b.term X.G (.pad (Bytes.bits k) i) = .pad k' i := by
  simp only [Book.term, h]
  exact dif_neg fun ⟨x, m⟩ => (g.shape _ m).2.1 e
theorem term_cover (g : X.Fine b) (h : b.key X.G (Bytes.bits k) = k') (e : b.Has (.cover k' i x)) : b.term X.G (.pad (Bytes.bits k) i) = .cover k' i x := by
  have m : ∃ x, b.Has (.cover k' i x) := ⟨x, e⟩
  simp only [Book.term, h, dif_pos m, (g.shape _ e).2.2.1 _ m.choose_spec]
theorem pad_old (h : X.Key u.book k k') (e : u.book.Has (.pad k' i)) : X.Gives S u (Bytes.str (.pad (Bytes.bits k) i)) (X.str (.pad k' i)) fun _ => True :=
  .intro fun _ f => ((str_old (term_pad f (h _ le_rfl f) e) e).mono fun _ _ _ => trivial).eq (congrArg Fin.val (flip_zero _))
theorem pad_covered (h : X.Key u.book k k') (e : u.book.Has (.cover k' i x)) :
    X.Gives S u (Bytes.str (.pad (Bytes.bits k) i)) (X.str (.cover k' i x) ^^^ X.bits x) fun _ => True :=
  .intro fun _ f => ((str_old (term_cover f (h _ le_rfl f) e) e).mono fun _ _ _ => trivial).eq (flip_val _ (f.shape _ e).2.2.2.1)
theorem pad_new (h : X.Key u.book k k') (m : u.mode.plain k' i = none) (e : ∀ x, ¬ u.book.Has (.cover k' i x)) (s : S (.pad k' i)) :
    X.Gives S u (Bytes.str (.pad (Bytes.bits k) i)) (X.str (.pad k' i)) (·.Has (.pad k' i)) := .intro fun _ f => by
  have a : u.book.key X.G (Bytes.bits k) = k' := h _ le_rfl f
  have now : u.book.term X.G (.pad (Bytes.bits k) i) = .pad k' i := by simp only [Book.term, a]; exact dif_neg fun ⟨x, m⟩ => e x m
  exact str_gives now (fun b le g c => term_pad g (h b le g) c) (.inr ⟨by simp only [Store.term, a, m, now], rfl, s⟩) nofun
theorem pad_send (h : X.Key u.book k k') (m : u.mode.plain k' i = some x) (hx : X.Key u.book y x) (lt : X.bits x < 2 ^ F.bits)
    (e : ∀ x', u.book.Has (.cover k' i x') → x' = x) (s : S (.cover k' i x)) : X.Gives S u (Bytes.str (.pad (Bytes.bits k) i)) (X.sent u.book k' x i ^^^ X.bits x)
      fun b => u.book.Has (.pad k' i) ∨ b.Has (.cover k' i x) := .intro fun w f => by
  have a : u.book.key X.G (Bytes.bits k) = k' := h _ le_rfl f
  by_cases c : u.book.Has (.pad k' i)
  · exact ((pad_old h c).mono fun _ _ _ => .inl c).eq (by rw [sent, if_pos c, Nat.xor_comm (X.bits x), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
  rw [sent, if_neg c]
  by_cases d : u.book.Has (.cover k' i x)
  · exact (pad_covered h d).mono fun _ n _ => .inr (d.up n.le)
  have none (x') : ¬ u.book.Has (.cover k' i x') := fun m => d (e x' m ▸ m)
  have off : u.book.bitsOf X.G x = X.bits x := by rw [← hx.bits f, ← (hx _ le_rfl f : u.book.key X.G _ = x), f.bitsOf_key]
  refine ((str_new d trivial (fun _ e => c ?_) (by simp only [Store.term, a, m, off]; rfl) s ?_ ?_ (by simp [Store.seals])).mono fun _ _ q => .inr q.1).eq (flip_val _ lt)
  · have := w.had f e
    simp only [Book.term, a] at this
    rwa [dif_neg fun ⟨x', m⟩ => none x' m] at this
  · refine w.fit.put d ⟨a ▸ f.key_simple, fun m => (has_put.1 m).elim nofun c, fun x' m => (has_put.1 m).elim (fun e => by cases e; rfl) (e x'), lt,
      (hx _ le_rfl f : u.book.key X.G _ = x) ▸ f.key_simple, fun m => has_put.2 (.inr (hx.has f m))⟩ nofun
      (fun _ _ _ x' e => by cases e; exact none x') nofun
  · exact fun b le g => term_cover g (h b ((le_put w.fit).trans le) g) ((has_put.2 (.inl rfl)).up le)
theorem seal_test {c} (h : X.Key u.book k k') (m : u.mode.sealing = false) (s : (k', c) ∈ u.book.sealed ∨ S (.cell k' c)) :
    let σ := if (k', c) ∈ u.book.sealed then Term.seal k' else .cell k' c
    X.Gives S u (sealOf k c) (.honest (.own (X.str σ))) (·.Has σ) := by
  intro σ
  refine .intro fun w f => ?_
  have a : u.book.key X.G (Bytes.bits k) = k' := h _ le_rfl f
  have now : u.book.term X.G (.cell (Bytes.bits k) c) = σ := by simp only [Book.term, a, σ]
  refine Gives.map (j := fun d => Seal.honest (.own d)) (str_gives now (fun b le g e => ?_) ?_ fun _ _ _ => ?_)
  · simp only [Book.term, (h b le g : b.key X.G _ = k')]
    by_cases q : (k', c) ∈ u.book.sealed <;> simp only [σ, q, if_true, if_false] at e ⊢
    exacts [if_pos (le.2 q), if_neg (g.shape _ e).2]
  · by_cases q : (k', c) ∈ u.book.sealed
    · exact .inl (by simpa only [σ, if_pos q] using (w.fit.sealed _ q).1)
    · exact .inr ⟨by simp only [Store.term, m, now]; rfl, by simp [Store.seals, m], by simpa only [σ, if_neg q] using s.resolve_left q⟩
  · simp only [σ]; split <;> nofun
theorem seal_bind {c} (h : X.Key u.book k k') (m : u.mode.sealing = true) (e : ¬ u.book.Has (.seal k') ∧ ¬ u.book.Has (.cell k' c)) (s : S (.seal k')) :
    X.Gives S u (sealOf k c) (.honest (.own (X.str (.seal k')))) fun b => b.Has (.seal k') ∧ (k', c) ∈ b.sealed := .intro fun w f => by
  have a : u.book.key X.G (Bytes.bits k) = k' := h _ le_rfl f
  have l : u.seals X.G (.cell (Bytes.bits k) c) = [(k', c)] := by simp only [Store.seals, m, a, if_true]
  refine Gives.map (j := fun d => Seal.honest (.own d)) (((str_new (σ := .seal k') e.1 trivial (fun _ q => ?_) (by simp only [Store.term, m, a]; rfl) s ?_ ?_
    (by simp [l, m])).mono fun _ _ q => ⟨q.1, q.2 _ (by simp [l])⟩).eq (congrArg Fin.val (flip_zero _)))
  · have := w.had f q
    simp only [Book.term, a] at this
    split at this
    exacts [e.1 this, e.2 this]
  · rw [l]; exact w.fit.put e.1 (a ▸ f.key_simple) nofun nofun (by simpa using e.2)
  · intro b le g
    simp only [Book.term, (h b ((le_put w.fit).trans le) g : b.key X.G _ = k')]
    exact if_pos (le.2 (List.mem_append_right _ (by simp [l])))
end Case

end KeyMoves.Bytes
