import Refine.Nunatak.Proof.Game.Count
import Refine.Nunatak.Proof.Party.Mid
import Refine.Nunatak.Proof.Bits
/-! # What the game keeps beside the parties' relations: the links, the transcripts and the log -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

abbrev ARec := Protocol.AttemptRec etaMac
abbrev NRec := Protocol.NonceRec

/-- The bytes after the header under each purpose, and what the sender's record shows of them. -/
def Told (s : String) (rest msg : Bytes) (r : ARec) (k : NRec) : Prop :=
  (s = "1" → r.message 0 = some msg ∧ ∃ m ∈ r.sent1, rest = body1 m) ∧
  (s = "2" → r.message 1 = some msg ∧ ∃ m ∈ r.sent2, ∃ x, x.length = 832 ∧ rest = x ++ body2 m) ∧
  (s = "3" → r.message 0 = some msg ∧ k.spent 0 = true ∧ ∃ m ∈ r.sent3, ∃ x, x.length = 4736 ∧ rest = x ++ body3 m) ∧
  (s = "close" → r.closed = true) ∧
  (s = "4" → r.message 1 = some msg ∧ k.spent 1 = true ∧ ∃ o ∈ r.sent4, ∃ x, x.length = 12891 ∧ rest = x ++ body4 o ∧
    ∀ m ∈ o, MaskRange m.2.2.2.2) ∧
  (s = "skip" → k.spent 1 = true ∧ r.sent4 = some none)
def Entry (M : Names) (st : MState) (e : Bytes × String × Bytes) : Prop := ∃ num msg r k rest, (e.1, num) ∈ M.attempts ∧
  st.find (M.attempt (e.1, num)) = some (r, k) ∧ msg.length < 2 ^ 30 ∧ e.2.2 = header e.1 num msg ++ rest ∧ Told e.2.1 rest msg r k
/-- The transcript of a step. -/
def Shaped (id : Name) (msg : Bytes) : Stage → Prop
  | .started _ log => ∃ x, x.length = 832 ∧ log = header id.1 id.2 msg ++ x
  | .answered _ log => ∃ x, x.length = 4736 ∧ log = header id.1 id.2 msg ++ x
  | .opened _ log _ => ∃ x, x.length = 12891 ∧ log = header id.1 id.2 msg ++ x
  | .done => True
variable (c : Corruption) (K : Keys)
/-- Each entry of the log is for an attempt whose honest signers took the message, and a signature for one that S marks. -/
def Logged (S : ℕ → Signer → Prop) (st : MState) : Prop := ∀ e ∈ st.log, ∃ j r k, st.find j = some (r, k) ∧
  (∀ i, ¬ c.At k.roles (roleOf i) → r.message i = some e.1) ∧ ∀ σ, e.2 = some σ → entry c K k r e.1 = [(e.1, some σ)] ∧
    (¬ c.At k.roles 2 ∧ S j 1 ∨ c.role k.roles = 2 ∧ S j 0)
structure Links (S : ℕ → Signer → Prop) (N : Notes) (st : MState) : Prop where
  ids : ∀ id ∈ N.names.attempts, id.1.length = 64 ∧ id.2 < 64
  sealed : ∀ e ∈ N.sealed, Entry N.names st e
  shaped : ∀ p, ∀ z ∈ (N.party p).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt, Shaped ((N.party p).id t) z.msg u
  log : Logged c K S st

/-- A record moves on and keeps what it has shown. -/
structure Later (r r' : ARec) (k k' : NRec) : Prop where
  same : SameR r r' ∧ SameN k k'
  first : r.message 0 ≠ none → r'.message 0 = r.message 0 ∧ r'.sent1 = r.sent1
  second : r.message 1 ≠ none → r'.message 1 = r.message 1 ∧ r'.sent2 = r.sent2
  third : k.spent 0 = true → r'.sent3 = r.sent3
  closed : r.closed = true → r'.closed = true
  fourth : k.spent 1 = true → r'.sent4 = r.sent4
  spent : ∀ i, k.spent i = true → k'.spent i = true
/-- All records move on. -/
def Moves (st st' : MState) : Prop := ∀ j r k, st.find j = some (r, k) → ∃ r' k', st'.find j = some (r', k') ∧ Later r r' k k'
variable {c K} {st st' : MState} {j : ℕ} {r r' : ARec} {k k' : NRec} {p : Party}
theorem Later.refl (h : SameN k k') (s : ∀ i, k.spent i = true → k'.spent i = true) : Later r r k k' :=
  ⟨⟨.refl r, h⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, id, fun _ => rfl, s⟩
theorem Moves.refl (st : MState) : Moves st st := fun _ r k f => ⟨r, k, f, .refl (.refl k) fun _ => id⟩
theorem Moves.endSession (st : MState) (p : Party) : Moves st (st.endSession p) := fun _ r k f =>
  ⟨r, _, find_endSession f, .refl ⟨rfl, rfl, rfl⟩ fun i h => by simp [NonceRec.endBy, h]⟩
theorem Moves.put (f : st.find j = some (r, k)) (h : Later r r' k k') (more : Log) : Moves st (st.put j r' k' more) := by
  intro j₁ r₁ k₁ f₁
  by_cases e : j₁ = j
  · subst e
    obtain ⟨rfl, rfl⟩ : r = r₁ ∧ k = k₁ := by simpa [f] using f₁
    exact ⟨r', k', find_put f h.same.1.2.1, h⟩
  by_cases e' : r₁.nonce = r'.nonce
  · obtain ⟨a, b⟩ := find_iff.1 f₁
    obtain rfl : k = k₁ := by
      have := (find_iff.1 f).2; rw [← h.same.1.2.1, ← e', b] at this; exact (Option.some.inj this).symm
    refine ⟨r₁, k', find_iff.2 ⟨by simpa [State.put, List.getElem?_set, Ne.symm e] using a, ?_⟩, .refl h.same.2 h.spent⟩
    have := (List.getElem?_eq_some_iff.1 b).1
    simp [State.put, ← e', this]
  · exact ⟨r₁, k₁, find_put_ne f₁ e e', .refl (.refl _) fun _ => id⟩
theorem Told.later {s rest msg} (h : Told s rest msg r k) (l : Later r r' k k') : Told s rest msg r' k' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => l.closed (a₄ e), fun e => ?_, fun e => ?_⟩
  · obtain ⟨x, y⟩ := a₁ e; obtain ⟨u, v⟩ := l.first (by simp [x]); rw [u, v]; exact ⟨x, y⟩
  · obtain ⟨x, y⟩ := a₂ e; obtain ⟨u, v⟩ := l.second (by simp [x]); rw [u, v]; exact ⟨x, y⟩
  · obtain ⟨w, x, y⟩ := a₃ e; obtain ⟨u, -⟩ := l.first (by simp [w]); rw [l.third x, u]; exact ⟨w, l.spent _ x, y⟩
  · obtain ⟨w, x, y⟩ := a₅ e; obtain ⟨u, -⟩ := l.second (by simp [w]); rw [l.fourth x, u]; exact ⟨w, l.spent _ x, y⟩
  · obtain ⟨x, y⟩ := a₆ e; rw [l.fourth x]; exact ⟨l.spent _ x, y⟩
theorem Entry.moves {M e} (h : Entry M st e) (m : Moves st st') : Entry M st' e := by
  obtain ⟨num, msg, r, k, rest, a, f, b, d, t⟩ := h
  obtain ⟨r', k', f', l⟩ := m _ r k f
  exact ⟨num, msg, r', k', rest, a, f', b, d, t.later l⟩
theorem entry_same (a : SameR r r') (b : SameN k k') (msg) : entry c K k' r' msg = entry c K k r msg := by
  unfold entry logEntry; rw [a.2.2.1, b.1, b.2.1]
theorem Logged.moves {S S' : ℕ → Signer → Prop} (h : Logged c K S st) (m : Moves st st') (s : ∀ j i, S j i → S' j i)
    {more : Log} (l : st'.log = more ++ st.log) (new : Logged c K S' { st' with log := more }) : Logged c K S' st' := by
  intro e he
  rcases List.mem_append.1 (l ▸ he) with x | x
  · exact new e x
  · obtain ⟨j, r, k, f, a, b⟩ := h e x
    obtain ⟨r', k', f', w⟩ := m j r k f
    refine ⟨j, r', k', f', fun i hi => ?_, fun σ e' => ?_⟩
    · have y := a i (w.same.2.1 ▸ hi)
      fin_cases i
      exacts [(w.first (by simp_all)).1.trans y, (w.second (by simp_all)).1.trans y]
    · rw [entry_same w.same.1 w.same.2, w.same.2.1]
      exact ⟨(b σ e').1, (b σ e').2.imp (fun x => ⟨x.1, s _ _ x.2⟩) fun x => ⟨x.1, s _ _ x.2⟩⟩

/-- The steps of p leave the marks of the other signers alone. -/
structure Frame (p : Party) (st st' : MState) : Prop where
  batches : st'.batches = st.batches
  lengths : st'.nonces.length = st.nonces.length ∧ st'.attempts.length = st.attempts.length
  nonces : ∀ a : ℕ, ∀ k ∈ st.nonces[a]?, ∃ k' ∈ st'.nonces[a]?, SameN k k' ∧
    ∀ i, k.roles (roleOf i) ≠ p → k'.live i = k.live i ∧ k'.spent i = k.spent i
  attempts : ∀ a : ℕ, ∀ r ∈ st.attempts[a]?, ∃ r' ∈ st'.attempts[a]?, SameR r r' ∧ ∀ i, r.batch.roles (roleOf i) ≠ p →
    r'.message i = r.message i ∧ r'.challenge i = r.challenge i ∧ (i = 0 → r'.topHeard = r.topHeard)
theorem Frame.refl (p) (st : MState) : Frame p st st :=
  ⟨rfl, ⟨rfl, rfl⟩, fun _ k h => ⟨k, h, .refl k, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ r h => ⟨r, h, .refl r, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
theorem Frame.trans {st'' : MState} (h : Frame p st st') (h' : Frame p st' st'') : Frame p st st'' := by
  refine ⟨h'.batches.trans h.batches, ⟨h'.lengths.1.trans h.lengths.1, h'.lengths.2.trans h.lengths.2⟩,
    fun a k e => ?_, fun a r e => ?_⟩
  · obtain ⟨k₂, e₂, x, u⟩ := h.nonces a k e
    obtain ⟨k₃, e₃, y, v⟩ := h'.nonces a k₂ e₂
    exact ⟨k₃, e₃, ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩, fun i w =>
      ⟨(v i (x.1 ▸ w)).1.trans (u i w).1, (v i (x.1 ▸ w)).2.trans (u i w).2⟩⟩
  · obtain ⟨r₂, e₂, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, u⟩ := h.attempts a r e
    obtain ⟨r₃, e₃, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩, v⟩ := h'.attempts a r₂ e₂
    exact ⟨r₃, e₃, ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩, fun i w =>
      ⟨(v i (a₁ ▸ w)).1.trans (u i w).1, (v i (a₁ ▸ w)).2.1.trans (u i w).2.1,
        fun z => ((v i (a₁ ▸ w)).2.2 z).trans ((u i w).2.2 z)⟩⟩
theorem Frame.endSession (st : MState) (p : Party) : Frame p st (st.endSession p) :=
  ⟨rfl, ⟨by simp [State.endSession], rfl⟩, fun _ k h => ⟨k.endBy p, by simp [State.endSession, Option.mem_def.1 h],
    ⟨rfl, rfl, rfl⟩, fun i w => by simp [NonceRec.endBy, w]⟩, (Frame.refl p st).attempts⟩
theorem Frame.put {i : Signer} (f : st.find j = some (r, k)) (own : k.roles (roleOf i) = p) (eq : r.batch.roles = k.roles)
    (hr : SameR r r') (hk : SameN k k') (a : k'.live i.rev = k.live i.rev ∧ k'.spent i.rev = k.spent i.rev)
    (b : r'.message i.rev = r.message i.rev ∧ r'.challenge i.rev = r.challenge i.rev ∧ (i = 1 → r'.topHeard = r.topHeard))
    (more : Log) : Frame p st (st.put j r' k' more) := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  have la := (List.getElem?_eq_some_iff.1 fa).1
  have ln := (List.getElem?_eq_some_iff.1 fn).1
  have other (i' : Signer) (w : k.roles (roleOf i') ≠ p) : i' = i.rev := by
    have : i' ≠ i := by rintro rfl; exact w own
    exact (by decide : ∀ a b : Signer, a ≠ b → a = b.rev) _ _ this
  refine ⟨rfl, by simp [State.put], fun x k₁ h => ?_, fun x r₁ h => ?_⟩
  · by_cases e : r.nonce = x
    · subst e
      obtain rfl : k = k₁ := Option.some.inj (fn.symm.trans h)
      exact ⟨k', by simp [State.put, hr.2.1, ln], hk, fun i' w => other i' w ▸ a⟩
    · exact ⟨k₁, by simpa [State.put, hr.2.1, List.getElem?_set, e] using h, .refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  · by_cases e : j = x
    · subst e
      obtain rfl : r = r₁ := Option.some.inj (fa.symm.trans h)
      refine ⟨r', by simp [State.put, la], hr, fun i' w => ?_⟩
      obtain rfl := other i' (eq ▸ w)
      exact ⟨b.1, b.2.1, fun z => b.2.2 ((by decide : ∀ a : Signer, a.rev = 0 → a = 1) _ z)⟩
    · exact ⟨r₁, by simpa [State.put, List.getElem?_set, e] using h, .refl _, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
theorem Frame.back {a : ℕ} {r'} (h : Frame p st st') (e : st'.attempts[a]? = some r') : ∃ r, st.attempts[a]? = some r := by
  have := (List.getElem?_eq_some_iff.1 e).1
  exact ⟨_, List.getElem?_eq_getElem (h.lengths.2 ▸ this)⟩
theorem Frame.find (h : Frame p st st') (f : st.find j = some (r, k)) : ∃ r' k', st'.find j = some (r', k') ∧ SameR r r' ∧
    SameN k k' ∧ (∀ i, k.roles (roleOf i) ≠ p → k'.live i = k.live i ∧ k'.spent i = k.spent i) ∧
    ∀ i, r.batch.roles (roleOf i) ≠ p →
      r'.message i = r.message i ∧ r'.challenge i = r.challenge i ∧ (i = 0 → r'.topHeard = r.topHeard) := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  obtain ⟨r', e, x, y⟩ := h.attempts j r fa
  obtain ⟨k', e', z, w⟩ := h.nonces _ k fn
  exact ⟨r', k', find_iff.2 ⟨e, x.2.1 ▸ e'⟩, x, z, w, y⟩
/-- Another party's notes stay sound. -/
theorem Frame.sound {p' n M} (h : Frame p st st') (d : p' ≠ p) (s : Sound p' n M st) : Sound p' n M st' := by
  refine ⟨?_, s.apart, s.counts, fun m hm => ?_, fun t a ha => ?_, fun z hz => ?_, fun b k' hk i j x y => ?_⟩
  · obtain ⟨a, b, c, d, e, g⟩ := s.names
    refine ⟨a, b, c, h.batches ▸ d, e.trans (List.ext_getElem? fun x => ?_), h.lengths.2 ▸ g⟩
    simp only [List.getElem?_map]
    cases o : st.nonces[x]? with
    | none => rw [List.getElem?_eq_none (h.lengths.1 ▸ List.getElem?_eq_none_iff.1 o)]
    | some k => obtain ⟨k', e', y, -⟩ := h.nonces x k o; rw [e']; simp [y.1]
  · obtain ⟨k, hk, i, x, y, z⟩ := s.nonces m hm
    obtain ⟨k', e', u, v⟩ := h.nonces _ k hk
    obtain ⟨v₁, v₂⟩ := v i (y ▸ d)
    exact ⟨k', e', i, u.1 ▸ x, u.1 ▸ y, by rw [v₁, v₂]; exact z⟩
  · obtain ⟨m, hm, r, hr, x, y, z, w⟩ := s.attempts t a ha
    obtain ⟨r', e', u, v⟩ := h.attempts _ r hr
    exact ⟨m, hm, r', e', x, u.2.1 ▸ y, u.1 ▸ z, fun o i q => (v i (by rw [← u.1, q]; exact d)).1.trans (w o i (u.1 ▸ q))⟩
  · obtain ⟨a, b, c, e, g⟩ := s.session z hz
    refine ⟨a, b, c, e, fun u hu t ht => ?_⟩
    obtain ⟨l, x, y, -⟩ := g u hu t ht
    obtain ⟨m, r, k, i, P⟩ := s.placed l
    obtain ⟨r', k', f', a₁, a₂, a₃, a₄⟩ := h.find P.find
    have F := (s.flight hz hu ht P).1
    refine ⟨l, x, y, (r', k'), f', ?_⟩
    have e := P.roles.2.2.1
    cases u with
    | started =>
      obtain ⟨b₁, b₂⟩ := a₃ 0 (F.1.trans_ne d); obtain ⟨b₃, -⟩ := a₄ 0 (e ▸ F.1.trans_ne d)
      exact ⟨a₂.1 ▸ F.1, b₃ ▸ F.2.1, b₁ ▸ F.2.2.1, b₂ ▸ F.2.2.2⟩
    | opened =>
      obtain ⟨b₁, b₂⟩ := a₃ 0 (F.1.trans_ne d); obtain ⟨b₃, b₄, b₅⟩ := a₄ 0 (e ▸ F.1.trans_ne d)
      exact ⟨a₂.1 ▸ F.1, b₃ ▸ F.2.1, b₄ ▸ F.2.2.1, b₅ rfl ▸ F.2.2.2.1, b₁ ▸ F.2.2.2.2.1, b₂ ▸ F.2.2.2.2.2⟩
    | answered =>
      obtain ⟨b₁, b₂⟩ := a₃ 1 (F.1.trans_ne d); obtain ⟨b₃, b₄, -⟩ := a₄ 1 (e ▸ F.1.trans_ne d)
      exact ⟨a₂.1 ▸ F.1, b₃ ▸ F.2.1, b₄ ▸ F.2.2.1, b₁ ▸ F.2.2.2.1, b₂ ▸ F.2.2.2.2⟩
    | done => exact F
  · have l := (List.getElem?_eq_some_iff.1 hk).1
    obtain ⟨k₁, e₁, u, v⟩ := h.nonces b _ (List.getElem?_eq_getElem (h.lengths.1 ▸ l))
    obtain rfl : k₁ = k' := Option.some.inj (e₁.symm.trans hk)
    obtain ⟨z, hz, w, hw, t, ht, rfl, g⟩ := s.live b _ (List.getElem?_eq_getElem (h.lengths.1 ▸ l)) i j (u.1 ▸ x)
      ((v i (by rw [← u.1, x]; exact d)).1 ▸ y)
    refine ⟨z, hz, w, hw, t, ht, rfl, ?_⟩
    obtain ⟨r, o, g⟩ := Option.map_eq_some_iff.1 g
    obtain ⟨r', e', q, -⟩ := h.attempts _ r o
    rw [e']; simp [q.2.1, g]

end Refine.Nunatak.Code
