import Channels.Proof.Format
import Consensus.Proof.Safety
/-! How the sessions change in one step, whatever the box and the store answer. -/
noncomputable section
namespace Channels
open Common Consensus Classical

variable {G : Setting} {st st' : State} {a b : ℕ} {s t : Session}

theorem lt_of_get (h : st.sessions[a]? = some s) : a < st.sessions.length := (List.getElem?_eq_some_iff.1 h).1
theorem put_self (s' : Session) (h : st.sessions[a]? = some s) : (st.put a s').sessions[a]? = some s' := by
  simp [State.put, lt_of_get h]
theorem put_ne (s' : Session) (h : b ≠ a) : (st.put a s').sessions[b]? = st.sessions[b]? := by
  simp [State.put, List.getElem?_set_ne h.symm]
theorem of_put {s' : Session} (h : (st.put a s').sessions[b]? = some t) :
    b = a ∧ t = s' ∨ b ≠ a ∧ st.sessions[b]? = some t := by
  by_cases e : b = a
  · subst e
    simp only [State.put, List.getElem?_set_self'] at h
    cases hb : st.sessions[b]? <;> simp [hb] at h
    exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨e, put_ne s' e ▸ h⟩
@[simp] theorem put_length (s' : Session) : (st.put a s').sessions.length = st.sessions.length := by simp [State.put]
theorem add_old (s' : Session) (h : st.sessions[a]? = some s) : (st.add s').sessions[a]? = some s := by
  simp only [State.add]; rw [List.getElem?_append_left (lt_of_get h)]; exact h
theorem add_new (s' : Session) : (st.add s').sessions[st.sessions.length]? = some s' := by simp [State.add]
theorem of_add {s' : Session} (h : (st.add s').sessions[b]? = some t) :
    b = st.sessions.length ∧ t = s' ∨ st.sessions[b]? = some t := by
  have hb := lt_of_get h
  simp only [State.add, List.length_append, List.length_singleton] at h hb
  by_cases e : b < st.sessions.length
  · exact .inr (by rwa [List.getElem?_append_left e] at h)
  · have : b = st.sessions.length := by omega
    subst this
    exact .inl ⟨rfl, by simpa using h.symm⟩
@[simp] theorem add_length (s' : Session) : (st.add s').sessions.length = st.sessions.length + 1 := by simp [State.add]
/-- A session after the corruption or use of party i. -/
def spoilt (G : Setting) (st : State) (i : ℕ) (s : Session) : Session :=
  { s with spoiled := s.spoiled ∨ s.ended = none ∧ Named G st i s.peer }
theorem spoil_get (i : ℕ) : (spoil G st i).sessions[a]? = st.sessions[a]?.map (spoilt G st i) := by
  simp only [spoil, List.getElem?_map]; rfl
@[simp] theorem spoil_length (i : ℕ) : (spoil G st i).sessions.length = st.sessions.length := by simp [spoil]

/-- What a session keeps. -/
structure Later (s s' : Session) : Prop where
  (dialer : s'.dialer = s.dialer) (ns : s'.ns = s.ns) (me : s'.me = s.me) (peer : s'.peer = s.peer) (ek : s'.ek = s.ek)
  listener : s.dialer = false → s'.ct = s.ct
  closed : ∀ e, s.ended = some e → s'.ended = some e ∧ s'.ct = s.ct ∧ (s'.accepted ↔ s.accepted) ∧
    (s'.spoiled ↔ s.spoiled)
  (shown : s.shown → s'.shown)
theorem Later.refl (s : Session) : Later s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, id⟩
theorem Later.spoilt (i : ℕ) (s : Session) : Later s (spoilt G st i s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, by simp [Channels.spoilt, h]⟩, id⟩
theorem Later.signed {s' : Session} (h : Later s s') (label ct : Bytes) : s'.signed label ct = s.signed label ct := by
  simp only [Session.signed, Session.body, h.dialer, h.ns, h.me, h.peer, h.ek]

/-- What a state keeps. -/
structure Moves (st st' : State) : Prop where
  sessions : ∀ (a : ℕ) s, st.sessions[a]? = some s → ∃ s', st'.sessions[a]? = some s' ∧ Later s s'
  tested : ∀ a, st.tested = some a → st'.tested = some a
  used : ∀ x ∈ st.used, x ∈ st'.used
theorem Moves.refl (st : State) : Moves st st := ⟨fun _ s h => ⟨s, h, .refl s⟩, fun _ h => h, fun _ h => h⟩
theorem Moves.put {s' : Session} (h : st.sessions[a]? = some s) (l : Later s s') : Moves st (st.put a s') :=
  ⟨fun b t hb => by
    by_cases e : b = a
    · subst e; cases h.symm.trans hb; exact ⟨s', put_self s' h, l⟩
    · exact ⟨t, (put_ne s' e).trans hb, .refl t⟩, fun _ h => h, fun _ h => h⟩
theorem Moves.add (s' : Session) : Moves st (st.add s') :=
  ⟨fun _ t hb => ⟨t, add_old s' hb, .refl t⟩, fun _ h => h, fun _ h => h⟩
theorem spoil_sessions (i : ℕ) (a : ℕ) (s : Session) (h : st.sessions[a]? = some s) :
    ∃ s', (spoil G st i).sessions[a]? = some s' ∧ Later s s' := ⟨_, by rw [spoil_get, h]; rfl, .spoilt i s⟩

theorem Moves.length (h : Moves st st') : st.sessions.length ≤ st'.sessions.length := by
  by_contra x
  obtain ⟨s', hs, -⟩ := h.sessions st'.sessions.length _ (List.getElem?_eq_getElem (by omega))
  exact absurd (lt_of_get hs) (lt_irrefl _)

theorem Partner.symm (h : Partner s t) : Partner t s := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨a.symm, b.symm, d.symm, c.symm, e.symm, f.symm, f ▸ g⟩
/-- A link stays. -/
theorem Link.moves {d l : ℕ} (h : Link st d l) (mv : Moves st st') : Link st' d l := by
  obtain ⟨s, t, e, hs, ht, sd, ⟨p1, p2, p3, p4, p5, p6, p7⟩, acc, lt, en, le⟩ := h
  obtain ⟨s', hs', ls⟩ := mv.sessions _ _ hs
  obtain ⟨t', ht', lt'⟩ := mv.sessions _ _ ht
  have td : t.dialer = false := by cases h : t.dialer <;> simp_all
  obtain ⟨c1, c2, c3, -⟩ := ls.closed e en
  refine ⟨s', t', e, hs', ht', ls.dialer ▸ sd, ?_, c3.2 acc, lt, c1, le⟩
  simp only [Partner, ls.dialer, ls.ns, ls.me, ls.peer, ls.ek, lt'.dialer, lt'.ns, lt'.me, lt'.peer, lt'.ek, c2,
    lt'.listener td]
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

variable {Q : Type} {R : Q → Type}
/-- Each answer keeps what a state keeps. -/
theorem answer_moves (G : Setting) (n m : ℕ) (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (fake : Option Key)
    (c : Call) (st : State) : Leaves (fun r => Moves st r.2) (answer G n m ask box fake c st) := by
  have stay : Leaves (fun r : Option Bytes × State => Moves st r.2) (pure (none, st) : Prog Q R _) := Moves.refl st
  cases c with
  | draw => exact leaves_bind (leaves_true _) fun _ _ => ⟨(Moves.refl st).1, fun _ h => h, fun _ h => h⟩
  | dial i ns peer =>
    simp only [answer]; split
    · split
      · exact leaves_bind (leaves_true _) fun _ _ => Moves.add _
      · exact stay
    · exact stay
  | listen i ns peer ek =>
    simp only [answer]; split
    · split
      · exact leaves_bind (leaves_true _) fun x _ => leaves_bind (leaves_true _) fun _ _ => Moves.add _
      · exact stay
    · exact stay
  | synAck a ct sig confirm =>
    simp only [answer]; split
    · rename_i s hs
      split
      · rename_i ho
        have later : ∀ ct k e acc, Later s { s with ct := ct, keys := k, ended := e, accepted := acc } := fun _ _ _ _ =>
          ⟨rfl, rfl, rfl, rfl, rfl, fun h => by simp [ho.1] at h, fun _ h => by simp [ho.2] at h, id⟩
        refine leaves_bind (leaves_true _) fun _ _ => ?_
        split
        · split
          · exact leaves_bind (leaves_true _) fun _ _ => Moves.put hs (later _ _ _ _)
          · exact Moves.put hs (later _ _ _ _)
        · exact Moves.put hs (later _ _ _ _)
      · exact stay
    · exact stay
  | ack a sig confirm =>
    simp only [answer]; split
    · rename_i s hs
      split
      · split
        · rename_i ho
          have later : ∀ e acc, Later s { s with ended := e, accepted := acc } := fun _ _ =>
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => by simp [ho.2] at h, id⟩
          refine leaves_bind (leaves_true _) fun _ _ => ?_
          split
          · exact ⟨(Moves.put hs (later _ _)).1, fun _ h => h, fun _ h => h⟩
          · exact Moves.put hs (later _ _)
        · exact stay
      · exact stay
    · exact stay
  | other i ns msg =>
    simp only [answer]; split
    · exact stay
    · exact leaves_bind (leaves_true _) fun _ _ => Moves.refl st
  | use i msg =>
    simp only [answer]; split
    · exact leaves_bind (leaves_true _) fun _ _ =>
        ⟨spoil_sessions i, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact stay
  | corrupt i => exact leaves_bind (leaves_true _) fun _ _ => ⟨spoil_sessions i, fun _ h => h, fun _ h => h⟩
  | revealKey a =>
    simp only [answer]; split
    · rename_i s hs
      split
      · exact Moves.put hs ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, fun _ => trivial⟩
      · exact stay
    · exact stay
  | revealState a =>
    simp only [answer]; split
    · rename_i s hs
      exact Moves.put hs ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, fun _ => trivial⟩
    · exact stay
  | test a =>
    simp only [answer]; split
    · split
      · rename_i h
        exact ⟨(Moves.refl st).1, fun _ e => by simp [h.2] at e, fun _ h => h⟩
      · exact stay
    · exact stay

end Channels
