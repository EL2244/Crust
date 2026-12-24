import Refine.ChainRelay.Proof.BoundedHeard
/-! Each event keeps the store bounded and in order. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

/-- A message adds to the store only as an ask that is taken or an offer that is recorded. -/
theorem receive_grows (C : Conf) (s : State) (now : ℕ) {p c : ℕ} (hp : p < c) (m : Bytes) : ∃ u, Shrinks c u (receive C s now p m) ∧
    (u = s ∨ (∃ t x, Shrinks c s t ∧ p < t.peers.length ∧ x.peer = p ∧ u = queue C t now x) ∨
     ∃ subject frame digest shape x, Message.decode m C.size C.payload = some (.announce subject frame digest) ∧
      C.layout.shape frame = some shape ∧ p < C.n ∧ u = trim C (listed (noted C (s.admit p) now p x)
        { peer := p, subject, frame, digest, shape } x (after now C.grace)) p) := by
  have h1 := (Shrinks.refl c s).admit hp
  unfold receive
  split
  · exact ⟨s, (Shrinks.refl c s).deliver hp m, .inl rfl⟩
  dsimp only
  split
  · exact ⟨s, h1, .inl rfl⟩
  have h2 : ∀ {u} (r : Bool × State), Shrinks c u r.2 → Shrinks c u (if r.1 then r.2 else r.2.count fun c =>
      { c with malformed := plus c.malformed 1 }) := fun r hr => ite_keeps hr (hr.count _)
  split
  · rename_i subject frame digest e
    have h3 : ∀ {u} (r : Bool × State), Shrinks c u r.2 → Shrinks c u
        (if r.1 ∧ p < C.n ∧ ours C subject then heed C r.2 now p else r.2) :=
      fun r hr => ite_keeps (hr.heed p) hr
    rcases announced_cases C (s.admit p) now p subject frame digest with e' | ⟨x, shape, hs, hn, e' | e'⟩
    · exact ⟨s, h2 (_, _) (h3 _ (by rw [e']; exact h1)), .inl rfl⟩
    · exact ⟨s, h2 (_, _) (h3 _ (e' ▸ h1.noted p x)), .inl rfl⟩
    · exact ⟨_, h2 (_, _) (h3 _ (e' ▸ .refl _ _)), .inr (.inr ⟨_, _, _, shape, x, e, hs, hn, rfl⟩)⟩
  · rename_i digest salt held _
    rcases asked_grows C (s.admit p) now p digest salt held (c := c) with g | ⟨t, x, g, hl, hx, e⟩
    · exact ⟨s, h2 _ (h1.trans g), .inl rfl⟩
    · exact ⟨_, h2 _ (e ▸ .refl _ _), .inr (.inl ⟨t, x, h1.trans g, hl ▸ admit_lt s p, hx, rfl⟩)⟩
  · exact ⟨s, h2 _ (h1.filled hp _ _), .inl rfl⟩
  · exact ⟨s, h2 (true, _) (h1.failed _ _), .inl rfl⟩
  · exact ⟨s, h2 (false, _) h1, .inl rfl⟩
theorem Bounded.receive (ok : Ok C s) (h : Bounded C s) {p : ℕ} (hp : p < 2 ^ 32) (m : Bytes) :
    Bounded C (receive C s now p m) := by
  obtain ⟨u, g, rfl | ⟨t, x, g', -, -, rfl⟩ | ⟨subject, frame, digest, shape, x, -, -, hn, rfl⟩⟩ :=
    receive_grows C s now hp m
  · exact h.shrinks g
  · exact ((h.shrinks g').queue x).shrinks g
  · exact (Bounded.heard ((ok.admit hp).noted hn x) (h.shrinks (((Shrinks.refl _ s).admit hp).noted p x))
      (o := { peer := p, subject, frame, digest, shape }) hn x _).shrinks g

theorem inv_start (f : C.Fits) : Inv C (start C) := by
  have e : ∀ p, (start C).peer p = {} := fun p =>
    forall_getD (P := (· = ({} : Peer))) (fun _ h => (List.mem_replicate.1 h).2) rfl p
  exact ⟨ok_start f, by simp [start], by simp [start], by simp [e], by simp [e], by simp [start], by simp [start],
    by simp only [e]; simp [start]⟩
theorem Inv.actions (h : Inv C s) (a : List Action) : Inv C { s with actions := a } :=
  ⟨h.1.actions a, h.2.shrinks (Shrinks.refl 0 s).same⟩
theorem Inv.step (f : C.Fits) (h : Inv C s) {e : Event} (he : e.Small) : Inv C (step C s e) := by
  refine ⟨h.1.step f he, ?_⟩
  cases e with
  | broadcast now m => exact h.2.broadcast m
  | vote now p m => exact h.2.vote p m
  | receive now p m => exact h.2.receive h.1 he.1 m
  | block now p b => exact h.2.shrinks ((Shrinks.refl _ s).block (Nat.lt_succ_self p) b)
  | unplayed now p m => exact h.2.shrinks ((Shrinks.refl 0 s).unplayed p m)
  | tick now => exact h.2.shrinks (Shrinks.tick f le_rfl h.1)
  | counts => exact h.2.shrinks (Shrinks.refl 0 s).same
theorem inv_run (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Inv C (run C events).1 :=
  foldl_keeps (P := fun r : State × List Action => Inv C r.1) (fun _ e he hr => (hr.step f (h e he)).actions []) _
    (inv_start f)

theorem sum_range_le {g : ℕ → ℕ} {b : ℕ} (n : ℕ) (h : ∀ p < n, g p ≤ b) : ((List.range n).map g).sum ≤ n * b := by
  simpa using List.sum_le_card_nsmul ((List.range n).map g) b fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact h p (List.mem_range.1 hp)
/-- A list whose items bear numbers below n, with at most b items for each number, has at most n b items. -/
theorem length_le_mul {α : Type} (g : α → ℕ) {b : ℕ} : ∀ (n : ℕ) (l : List α), (∀ x ∈ l, g x < n) →
    (∀ p, l.countP (g · = p) ≤ b) → l.length ≤ n * b
  | 0, l, h, _ => by
    cases l with
    | nil => simp
    | cons x l => exact absurd (h x (by simp)) (by simp)
  | n + 1, l, h, hb => by
    have := length_le_mul g n (l.filter (¬g · = n)) (fun x hx => by
      have := h x (List.mem_of_mem_filter hx); have := (List.mem_filter.1 hx).2; simp at this; omega)
      fun p => (List.filter_sublist.countP_le).trans (hb p)
    have e := List.length_eq_countP_add_countP (g · = n) (l := l)
    have := hb n
    rw [← List.countP_eq_length_filter] at *
    simp only [decide_not, Bool.not_eq_true, Bool.decide_eq_false] at *
    rw [Nat.succ_mul]; omega
theorem peers_eq (s : State) : s.peers = (List.range s.peers.length).map s.peer := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp [State.peer, List.getD_eq_getElem?_getD, h]
/-- Each wanted slot is listed as the announcement of a validator. -/
theorem Inv.wants_le (h : Inv C s) : s.wants.length ≤ C.n * (2 * C.announced) := by
  have nd : (s.wants.map (·.slot)).Nodup := List.pairwise_map.2 (h.2.wants.1.imp below_ne)
  have := (List.subperm_of_subset nd (l₂ := (List.range C.n).flatMap fun p => (s.peer p).announced) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (h.2.wants.2 x hx)
    exact List.mem_flatMap.2 ⟨o.peer, List.mem_range.2 ((h.1.wants x hx).1 o ho).1,
      (h.2.offers _ _).2 ⟨x, hx, rfl, o, ho, rfl⟩⟩).length_le
  rw [List.length_map, List.length_flatMap] at this
  exact this.trans (sum_range_le _ fun p hp => by simpa [hp] using (h.2.announced p).1)
theorem Inv.waiting_le (h : Inv C s) : s.waiting.length ≤ s.peers.length * C.waiting :=
  length_le_mul (·.peer) _ _ (fun x hx => (h.1.waiting x hx).1) h.2.waiting
/-- The lengths of the lists in a state that keeps the invariant. -/
theorem Inv.sizes (f : C.Fits) (h : Inv C s) : s.wants.length ≤ 2 ^ 33 ∧ s.waiting.length ≤ 2 ^ 48 ∧
    (s.peers.map (·.votes.length)).sum ≤ 2 ^ 48 ∧ s.kept.length ≤ 2 ^ 16 ∧ s.held.length ≤ 1024 ∧
    ∀ p, (s.peer p).votes.length ≤ 2 ^ 16 ∧ (s.peer p).announced.length ≤ 2 ^ 17 := by
  obtain ⟨r1, r2, r3, r4⟩ := f.room
  have each : ∀ p, (s.peer p).votes.length ≤ 2 ^ 16 ∧ (s.peer p).announced.length ≤ 2 ^ 17 := fun p => by
    have a := h.2.votes p
    have b := (h.2.announced p).1
    split at a <;> simp only [*, if_true, if_false] at b <;> omega
  refine ⟨h.wants_le.trans ((Nat.mul_le_mul f.n.2 (Nat.mul_le_mul_left 2 r3)).trans (by norm_num)),
    h.waiting_le.trans ((Nat.mul_le_mul h.1.peers.2 r4).trans (by norm_num)), ?_, h.2.kept.1.trans r1, h.2.held.1, each⟩
  rw [peers_eq s, List.map_map]
  exact (sum_range_le _ fun p _ => (each p).1).trans ((Nat.mul_le_mul_right _ h.1.peers.2).trans (by norm_num))

end Refine.ChainRelay.Spec
