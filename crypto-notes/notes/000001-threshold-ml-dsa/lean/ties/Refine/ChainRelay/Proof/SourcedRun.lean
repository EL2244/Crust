import Refine.ChainRelay.Proof.SourcedCut
/-! The grounds of a run: each event keeps offers, votes and announcements tied to the events so far. -/
namespace Refine.ChainRelay.Spec.Src
variable (C : Conf) (events : List Event)

def Voted (P : List Event) (p : ℕ) (m : Bytes) : Prop :=
  (∃ t, .vote t p m ∈ P) ∧ ∃ x ∈ readSubject m C.payload, ∃ y ∈ readVarint m x.len, y.1 = p
def Good : Action → Prop
  | .broadcast a => ∃ t m k, Sent C events t m k ∧ a = k.announce
  | .send _ _ => True
  | .deliver p m => (∃ t, .receive t p m ∈ events ∧ ¬isRelay m) ∨ Shown C events p m ∨
      ∃ i o parts, Rebuilt C events p m i o parts
  | .replay p m => Voted C events p m

/-- The grounds after i events. -/
def ground (i : ℕ) : Grounds where
  O p subject frame digest sh :=
    (∃ e ∈ events.take i, e.brings C p = some (.announce subject frame digest)) ∧ C.layout.shape frame = some sh
  V p l := ∀ c ∈ l, Voted C events p c.1 ∧ c.2.2.2 = C.partDigest c.2.2.1
  K a m := ∃ t k, (Sent C events t m k ∧ a = k.announce) ∧ ours C m
  A := Good C events
  send _ _ := trivial
  replay _ _ c h hc := (h c hc).1
  broadcast _ m := fun ⟨t, k, h, _⟩ => ⟨t, m, k, h⟩

/-- The same within a tick from the state s: offers have their twins in s, and votes are those of s. -/
def within (i : ℕ) (s : State) : Grounds where
  O p subject frame digest sh := (ground C events i).O p subject frame digest sh ∧ ∃ x ∈ s.wants, ∃ o ∈ x.offers,
    o.peer = p ∧ o.subject = subject ∧ o.frame = frame ∧ o.digest = digest ∧ o.shape = sh
  V p l := (ground C events i).V p l ∧ l = cores (s.peer p)
  K := (ground C events i).K
  A := Good C events
  send _ _ := trivial
  replay _ _ c h hc := (h.1 c hc).1
  broadcast _ m := fun ⟨t, k, h, _⟩ => ⟨t, m, k, h⟩

variable {C events} {s : State} {i : ℕ}

theorem loose : (ground C events i).Loose := fun _ _ _ h hv c hc => hv c (h hc)
theorem later (h : From (ground C events i) s) : From (ground C events (i + 1)) s :=
  ⟨fun x hx o ho => by
    obtain ⟨⟨e, he, h1⟩, h2⟩ := h.wants x hx o ho
    exact ⟨⟨e, List.take_subset_take_left _ (Nat.le_succ i) he, h1⟩, h2⟩, h.peers, h.kept, h.actions⟩
theorem want_mem {w : ℕ} {o : Offer} (h : o ∈ (s.want w).offers) : s.want w ∈ s.wants := by
  unfold State.want at h ⊢
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases e : s.wants[w]? with
  | none => rw [e] at h; cases h
  | some y => exact List.mem_of_getElem? e

theorem built {now : ℕ} (e : events[i]? = some (.tick now)) :
    Built C (within C events i (before C events i)) := by
  rintro t ht o ⟨⟨h1, h2⟩, x, hx, u, hu, e1, e2, e3, e4, e5⟩ m hm
  have hp : ∀ subject, part t subject = part (before C events i) subject := fun subject =>
    funext fun j => part_congr (ht.peers j).2 subject
  obtain ⟨a, b⟩ := rebuild_some (fun y hy => by
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hy
    exact part_sound (fun p c hc => ((ht.peers p).1 c hc).2) hj) hm
  rw [hp, ← e2, ← e3, ← e5] at a b
  rw [← e2, ← e3, ← e4] at h1
  rw [← e3, ← e5] at h2
  exact .inr (.inr ⟨i, u, _, ⟨_, e, x, hx, hu, List.mem_cons_self⟩, e1, h1, h2, e4 ▸ a, b⟩)

theorem step_from {e : Event} (he : events[i]? = some e) (h : From (ground C events i) (before C events i)) :
    From (ground C events (i + 1)) (step C (before C events i) e) := by
  have hm : e ∈ events := List.mem_of_getElem? he
  have hm' : e ∈ events.take (i + 1) := List.mem_of_getElem? (i := i) (by simp [he])
  cases e with
  | broadcast now m =>
    exact (later h).broadcast loose fun x hx ep heard k hk => cut_message hk ▸
      ⟨now, _, ⟨⟨hm, x, hx, cut_heard hk⟩, rfl⟩, by simp [ours, Option.mem_def.1 hx, ep]⟩
  | vote now p m =>
    refine (later h).vote loose fun x hx j part cs hj hv c hc => ?_
    rcases List.mem_append.1 hc with hc | hc
    · exact hv c hc
    · rw [List.mem_singleton.1 hc]; exact ⟨⟨⟨now, hm⟩, x, hx, _, hj, rfl⟩, rfl⟩
  | receive now p m =>
    refine (later h).receive (fun hr => .inl ⟨now, hm, hr⟩)
      (fun subject frame digest hd sh hs => ⟨⟨_, hm', by simp [Event.brings, hd]⟩, hs⟩)
      (fun subject frame digest hd hp _ _ ⟨t, k, h1, h2⟩ =>
        .inr (.inl ⟨⟨t, k, h1.1⟩, h2, hp, _, hm, by simp [Event.brings, hd, Message.isAnnounce]⟩))
      fun d sent hd w o ho hp bits hb parts hg m' hr => ?_
    rw [gather_admit] at hg
    obtain ⟨a, b⟩ := rebuild_some (gather_sound (fun q c hc => (h.peers q c hc).2) hg) hr
    obtain ⟨h1, h2⟩ := h.want w o ho
    refine .inr (.inr ⟨i, o, _, ⟨_, he, _, want_mem ho, ho, ?_⟩, hp, hp ▸ h1, h2, a, b⟩)
    have hb : readBits sent o.shape.signers.length = some bits := hb
    have hg : gather C _ _ _ _ _ = some parts := hg
    simp [atHand, Event.brings, hp, hd, hb, hg]
  | block now p b => exact (later h).block loose p b
  | unplayed now p m => exact (later h).unplayed p m
  | tick now =>
    have h1 : From (within C events i (before C events i)) (before C events i) :=
      ⟨fun x hx o ho => ⟨h.wants x hx o ho, x, hx, o, ho, rfl, rfl, rfl, rfl, rfl⟩, fun p => ⟨h.peers p, rfl⟩,
        h.kept, h.actions⟩
    have h2 := h1.tick (C := C) (now := now) (built he)
    exact later ⟨fun x hx o ho => (h2.wants x hx o ho).1, fun p => (h2.peers p).1, h2.kept, h2.actions⟩
  | counts => exact ⟨(later h).wants, h.peers, h.kept, h.actions⟩

theorem run_snoc (l : List Event) (e : Event) : run C (l ++ [e]) =
    ({ step C (run C l).1 e with actions := [] }, (run C l).2 ++ (step C (run C l).1 e).actions) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem run_from (i : ℕ) (hi : i ≤ events.length) :
    From (ground C events i) (before C events i) ∧ ∀ a ∈ (run C (events.take i)).2, Good C events a := by
  induction i with
  | zero =>
    refine ⟨⟨fun _ h => (by cases h), fun p c hc => ?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩,
      fun _ h => (by cases h)⟩
    simp only [before, run, List.take_zero, List.foldl_nil, start, State.peer, List.getD_eq_getElem?_getD,
      List.getElem?_replicate] at hc
    split at hc <;> cases hc
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := step_from (List.getElem?_eq_getElem (by omega)) h1
    have e := run_snoc (C := C) (events.take i) (events[i]'(by omega))
    rw [← List.take_succ_eq_append_getElem (by omega)] at e
    refine ⟨?_, fun a ha => ?_⟩
    · unfold before; rw [e]
      exact ⟨h3.wants, h3.peers, h3.kept, fun _ h => (by cases h)⟩
    · rw [e] at ha
      rcases List.mem_append.1 ha with ha | ha
      exacts [h2 a ha, h3.actions a ha]

theorem good (a : Action) (h : a ∈ (run C events).2) : Good C events a :=
  (run_from events.length le_rfl).2 a (by rwa [List.take_length])

end Refine.ChainRelay.Spec.Src
