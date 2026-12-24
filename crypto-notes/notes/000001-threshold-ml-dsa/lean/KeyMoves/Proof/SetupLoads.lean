import KeyMoves.Proof.SetupRuns

/-! # Working keys and padded loads, on symbols -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q j : ℕ} {su : T.Name} {x : Setup T} {K : Com T}
  {a : Act T}

theorem put_has {α : Type} (f : Local T → α) {y : Local T} {b : α} (e : f (st.place q) = b) (h : f y = f (st.place p)) : f ((st.put p y).place q) = b :=
  (put_keeps f h).trans e
theorem put_had {α : Type} (f : Local T → α) {y : Local T} {b : α} (e : f ((st.put p y).place q) = b) (h : f y = f (st.place p)) : f (st.place q) = b :=
  (put_keeps f h).symm.trans e
/-- An admitted set-up stays as it is, or it goes with all that stands on it. -/
theorem Did.keeps_setup (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s a s') (e : (s.place p).setups su = some x) (ha : x.admitted = true) :
    (s'.place p).setups su = some x ∨ ((∀ kid, ∀ w ∈ (s'.place p).works kid, w.su ≠ su) ∧ (∀ name, ∀ l ∈ (s'.place p).loads name, l.order.su ≠ su) ∧
      ∀ y ∈ (s'.place p).salt, y.2.2 ≠ su) := by
  cases d <;> first | exact .inl e | exact .inl (put_has (·.setups su) e rfl) | skip
  case accept q n list r K kind I su' live step inv _ _ name =>
    refine .inl ?_
    show ((s.put q _).place p).setups su = _
    rw [State.put_place]; split
    · subst p
      refine (update_of_ne ?_ _ _).trans e
      rintro rfl
      have seat := h.seat_of_run (.head live.run)
      have := (h.setup_ok hH e seat).2
      rw [name, h.accept_fresh hH live.run (by omega)] at this; cases this
    · exact e
  case admit q kind L heard list K j x' su' _ _ held _ =>
    refine .inl ?_
    show ((s.put q _).place p).setups su = _
    rw [State.put_place]; split
    · subst p
      by_cases f : su = su'
      · subst f; cases e.symm.trans held; simp [← ha]
      · exact (update_of_ne f _ _).trans e
    · exact e
  case dropSetup q su' K j _ =>
    rw [State.put_place]; split
    · subst p
      by_cases f : su = su'
      · subst f; exact .inr ⟨fun _ _ e => by simpa using (Option.filter_eq_some_iff.1 e).2, fun _ _ e => by simpa using (Option.filter_eq_some_iff.1 e).2,
          fun _ e => by simpa using (Option.filter_eq_some_iff.1 e).2⟩
      · exact .inl ((update_of_ne f _ _).trans e)
    · exact .inl e
  case erase q _ _ _ _ _ _ _ _ _ _ _ =>
    show ((s.put q _).place p).setups su = _ ∨ (∀ kid, ∀ w ∈ ((s.put q _).place p).works kid, _) ∧ (∀ kid, ∀ w ∈ ((s.put q _).place p).loads kid, _) ∧
      ∀ w ∈ ((s.put q _).place p).salt, _
    rw [State.put_place]; split
    · exact .inr ⟨nofun, nofun, nofun⟩
    · exact .inl e
theorem Did.salt (d : Did D C k s a s') {y} (e : (s'.place p).salt = some y) : (s.place p).salt = some y ∨
    ∃ x j, s.Admits D p y.2.2 x j ∧ x.kind ≠ .pairs := by
  cases d <;> first | exact .inl e | exact .inl (put_had (·.salt) e rfl) | skip
  all_goals rcases put_cases (P := fun z => z.salt = some y) e with ⟨rfl, e⟩ | ⟨-, e⟩ <;> first | exact .inl e | cases e | skip
  · exact .inl (Option.filter_eq_some_iff.1 e).1
  · exact .inr ⟨_, _, ‹_›, ‹_›⟩
theorem Trace.salt_ok (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {y} (e : (s.place p).salt = some y) :
    ∃ x ∈ (s.place p).setups y.2.2, x.admitted = true ∧ x.kind ≠ .pairs := by
  refine h.all (P := fun s => (s.place p).salt = some y → ∃ x ∈ (s.place p).setups y.2.2, x.admitted = true ∧ x.kind ≠ .pairs) nofun
    (fun s₀ pre a s₁ _ h₀ d ih e => ?_) hs e
  obtain ⟨x, a, b, c⟩ : ∃ x ∈ (s₀.place p).setups y.2.2, x.admitted = true ∧ x.kind ≠ .pairs :=
    (d.salt e).elim ih fun ⟨x, _, a, b⟩ => ⟨x, a.setup, a.admitted, b⟩
  exact ⟨x, (d.keeps_setup hH h₀ a b).resolve_right fun f => f.2.2 y e rfl, b, c⟩

def LoadHeld (D : Design T) (s : State T) (p : ℕ) (name : T.Name) (l : Load T) : Prop := ∃ j, (s.place p).seat = some (l.order.K, j) ∧
  name = D.H (.order l.order) ∧ l.order.preparers.Nodup ∧ j ∈ l.order.preparers ∧ (∃ G ∈ (s.place p).gen, l.order.gen = D.H (.genesis G)) ∧
  (∀ y ∈ l.last, ∃ e, y.1 = D.H (.chain name e)) ∧ ∃ x ∈ (s.place p).setups l.order.su, x.admitted = true ∧ x.kind ≠ .pairs ∧
    (∀ v ∈ l.order.preparers, v ∈ x.L) ∧ 2 * (D.forest x.K x.kind x.L).degree + 1 ≤ l.order.preparers.length
/-- A padded load at a preparer comes from a request that passed its tests. -/
theorem Trace.load_ok (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {name l} (e : (s.place p).loads name = some l) (hK : (s.place p).seat = some (K, j)) :
    name = D.H (.order l.order) ∧ l.order.K = K ∧ l.order.preparers.Nodup ∧ j ∈ l.order.preparers ∧ (∃ G ∈ (s.place p).gen, l.order.gen = D.H (.genesis G)) ∧
    ∃ x ∈ (s.place p).setups l.order.su, x.admitted = true ∧ x.kind ≠ .pairs ∧ (∀ v ∈ l.order.preparers, v ∈ x.L) ∧
      2 * (D.forest x.K x.kind x.L).degree + 1 ≤ l.order.preparers.length ∧ ∀ y ∈ l.last, ∃ e, y.1 = D.H (.chain name e) := by
  suffices LoadHeld D s p name l by
    obtain ⟨j', a, b, c, d, f, g, x, i, m, n, o, u⟩ := this
    cases a.symm.trans hK; exact ⟨b, rfl, c, d, f, x, i, m, n, o, u, g⟩
  clear hK
  refine h.all (P := fun s => ∀ l, (s.place p).loads name = some l → LoadHeld D s p name l) nofun (fun s₀ pre a s₁ _ h₀ d ih l e => ?_) hs l e
  have keep {x} (a : x ∈ (s₀.place p).setups l.order.su) (b : x.admitted = true) : x ∈ (s₁.place p).setups l.order.su :=
    (d.keeps_setup hH h₀ a b).resolve_right fun f => f.2.1 name l e rfl
  rcases d.loads e with e' | ⟨rfl, rfl, last⟩ | ⟨v, l₀, own, -, e', -, rfl⟩
  · obtain ⟨j, a, b, c, f, ⟨G, g, g'⟩, i, x, m, n, o⟩ := ih l e'
    exact ⟨j, d.before.seat _ _ a, b, c, f, ⟨G, d.before.gen _ _ g, g'⟩, i, x, keep m n, n, o⟩
  · have later := d.before
    obtain ⟨o, wire, _⟩ := l
    cases d with | sendTerm member admits salt _ gen own nodup sub size _ me =>
    obtain ⟨x, a, -, b⟩ := h₀.salt_ok hH (.head _) salt
    cases admits.setup.symm.trans a
    exact ⟨_, later.seat _ _ (own ▸ member.seat), rfl, nodup, (List.of_mem_zip me).1, ⟨_, later.gen _ _ member.gen, gen⟩, by cases last; nofun,
      _, keep a admits.admitted, admits.admitted, b, sub, size⟩
  · obtain ⟨j, a, b, c, f, ⟨G, g, g'⟩, -, x, m, n, o⟩ := ih l₀ e'
    exact ⟨j, d.before.seat _ _ a, b, c, f, ⟨G, d.before.gen _ _ g, g'⟩, by rintro _ ⟨⟩; exact ⟨v, rfl⟩, x, keep m n, n, o⟩
def WorkHeld (D : Design T) (s : State T) (p : ℕ) (kid : T.Name) (w : Work T) : Prop := ∃ K j,
    (s.place p).seat = some (K, j) ∧ ∃ G ∈ (s.place p).gen, ∃ x ∈ (s.place p).setups w.su, x.admitted = true ∧ ∃ Q : Finset ℕ,
      (∀ l ∈ Q, s.Signed D K l (.claim K l .loaded kid)) ∧
      ((∃ R rest, kid = D.H (.bare (D.H (.genesis G)) K R w.su w.shift rest) ∧ w.use = .shift R ∧ Q ⊆ x.L ∧ 2 * K.f + 1 ≤ #Q) ∨
       ∃ o : Order T, kid = D.H (.padded (D.H (.chain (D.H (.order o)) w.shift))) ∧ w.use = .mask (D.H (.order o)) ∧ o.su = w.su ∧
         o.gen = D.H (.genesis G) ∧ o.K = K ∧ x.kind ≠ .pairs ∧ Q ⊆ o.preparers.toFinset ∧ K.f + 1 ≤ #Q)
theorem Trace.work_held (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {kid w} (e : (s.place p).works kid = some w) : WorkHeld D s p kid w := by
  refine h.all (P := fun s => (s.place p).works kid = some w → WorkHeld D s p kid w) nofun (fun s₀ pre a s₁ _ h₀ d ih e => ?_) hs e
  have keep {x} (a : x ∈ (s₀.place p).setups w.su) (b : x.admitted = true) : x ∈ (s₁.place p).setups w.su :=
    (d.keeps_setup hH h₀ a b).resolve_right fun f => f.1 kid w e rfl
  rcases d.works e with e' | ⟨K, j, G, x, Q, m, a, sig, f⟩
  · obtain ⟨K, j, a, G, b, x, c, f, Q, g, i⟩ := ih e'
    exact ⟨K, j, d.before.seat _ _ a, G, d.before.gen _ _ b, x, keep c f, f, Q, fun l hl => d.before.signed (g l hl), i⟩
  · exact ⟨K, j, d.before.seat _ _ m.seat, G, d.before.gen _ _ m.gen, x, keep a.setup a.admitted, a.admitted, Q, fun l hl => d.before.signed (sig l hl),
      f.imp (fun ⟨R, rest, _, f⟩ => ⟨R, rest, f⟩) fun ⟨o, _, f⟩ => ⟨o, f⟩⟩
theorem Trace.work_seat (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {kid w} (e : (s.place p).works kid = some w) :
    ∃ K j, (s.place p).seat = some (K, j) := let ⟨K, j, a, _⟩ := h.work_held hH hs e; ⟨K, j, a⟩
/-- A working key has one of two names, which fix set-up, use and shift, and it has its signers. -/
theorem Trace.work_ok (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) {kid w} (e : (s.place p).works kid = some w)
    (hK : (s.place p).seat = some (K, j)) :
    ∃ G ∈ (s.place p).gen, ∃ x ∈ (s.place p).setups w.su, x.admitted = true ∧ ∃ Q : Finset ℕ, (∀ l ∈ Q, st.Signed D K l (.claim K l .loaded kid)) ∧
      ((∃ R rest, kid = D.H (.bare (D.H (.genesis G)) K R w.su w.shift rest) ∧ w.use = .shift R ∧ Q ⊆ x.L ∧ 2 * K.f + 1 ≤ #Q) ∨
       ∃ o : Order T, kid = D.H (.padded (D.H (.chain (D.H (.order o)) w.shift))) ∧ w.use = .mask (D.H (.order o)) ∧ o.su = w.su ∧
         o.gen = D.H (.genesis G) ∧ o.K = K ∧ x.kind ≠ .pairs ∧ Q ⊆ o.preparers.toFinset ∧ K.f + 1 ≤ #Q) := by
  obtain ⟨K', j', a, G, b, x, c, d, Q, f, g⟩ := h.work_held hH hs e
  cases a.symm.trans hK
  exact ⟨G, b, x, c, d, Q, fun l hl => (h.before hs).signed (f l hl), g⟩
/-- A name fixes its working key and genesis. -/
theorem Trace.work_eq (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) (hs' : s' ∈ tr) {kid w w'} (e : (s.place p).works kid = some w)
    (e' : (s'.place q).works kid = some w') : w' = w ∧ (s'.place q).gen = (s.place p).gen := by
  obtain ⟨K, -, -, G, g, _, -, -, _, -, f⟩ := h.work_held hH hs e
  obtain ⟨K', -, -, G', g', _, -, -, _, -, f'⟩ := h.work_held hH hs' e'
  rw [g, g']; clear e e' g g'
  obtain ⟨su, use, shift⟩ := w; obtain ⟨su', use', shift'⟩ := w'
  rcases f with ⟨R, rest, rfl, a, -⟩ | ⟨o, rfl, a, b, c, -⟩ <;> rcases f' with ⟨R', rest', f, a', -⟩ | ⟨o', f, a', b', c', -⟩ <;>
    simp only [hH.eq_iff, reduceCtorEq, Word.bare.injEq, Word.genesis.injEq, Word.padded.injEq, Word.chain.injEq, Word.order.injEq] at *
  · simp_all
  · obtain ⟨rfl, rfl⟩ := f; subst a a' b b'
    exact ⟨rfl, congrArg some (Word.genesis.inj (hH (c'.symm.trans c)))⟩

end KeyMoves
