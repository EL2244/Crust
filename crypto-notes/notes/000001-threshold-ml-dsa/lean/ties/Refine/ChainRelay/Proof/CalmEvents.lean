import Refine.ChainRelay.Proof.CalmRounds
/-! What each event does beyond quiet steps: an announcement, an ask that is taken, an answer. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} (s : State) {now : ℕ}

theorem broadcast_cases (m : Bytes) : Quiet s (broadcast C s now m).2 ∨ ∃ t k rest, Quiet s t ∧ rest ⊆ t.kept ∧
    (broadcast C s now m).2 = announce C { t with kept := rest } now k ∧
    ((∃ j ∈ t.kept, k = { j with repeated := true }) ∨
      ∃ x, readSubject m C.payload = some x ∧ cut C now x m (announcers s x.slot) = some k) := by
  unfold broadcast; split
  · exact .inl (.refl s)
  · rename_i x hx
    split
    · exact .inl (.refl s)
    · extract_lets s₁ s₂
      have h₁ : Quiet s s₁ := (quiet_thank ..).trans (quiet_markHeld ..)
      have h₂ : Quiet s s₂ := by
        unfold s₂; split; exacts [h₁, h₁.trans (quiet_reach ..)]
      clear_value s₂
      split
      · exact .inl h₂
      · split
        · rename_i k rest e
          refine .inr ⟨s₂, k, rest, h₂, ?_, rfl, ?_⟩ <;> unfold «recall» at e <;> split at e
          · cases e; exact (List.eraseIdx_sublist ..).subset
          · obtain ⟨new, -, e⟩ := Option.map_eq_some_iff.1 e
            cases e; exact List.filter_sublist.subset
          · rename_i old j e'
            cases e
            obtain ⟨i, -, e'⟩ := Option.bind_eq_some_iff.1 e'
            obtain ⟨y, e', c⟩ := Option.map_eq_some_iff.1 e'
            cases c
            exact .inl ⟨old, List.mem_of_getElem? (Option.filter_eq_some_iff.1 e').1, rfl⟩
          · obtain ⟨new, e', e⟩ := Option.map_eq_some_iff.1 e
            cases e; exact .inr ⟨x, (Option.filter_eq_some_iff.1 hx).1, e'⟩
        · exact .inl (h₂.trans (.count s₂ fun c => { c with whole := plus c.whole 1 }))

theorem least_mem {α : Type} (r : α → α → Bool) (l : List α) {x : α} (h : least r l = some x) : x ∈ l := by
  have : ∀ (l : List α) (b : Option α), l.foldl (fun best x => match best with
      | some y => if r x y then some x else some y
      | none => some x) b = some x → x ∈ l ∨ b = some x := by
    intro l; induction l with
    | nil => exact fun b h => .inr h
    | cons y l ih =>
      intro b h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · dsimp only at h
        split at h
        · split at h
          · cases h; exact .inl (by simp)
          · exact .inr h
        · cases h; exact .inl (by simp)
  exact (this l none h).resolve_right (by simp)
/-- The state after the ask w for the certificate x at place k was taken. -/
def took (k : ℕ) (x : Kept) (w : Waiting) : State :=
  { s with kept := s.kept.set k { x with taken := x.taken ++ [w.peer] }, waiting := s.waiting ++ [w] }
theorem asked_cases (p : ℕ) (d salt held : Bytes) : (asked C s now p d salt held).2 = s ∨
    (asked C s now p d salt held).2 = refuse s p d ∨
    ∃ k x w u, s.kept[k]? = some x ∧ w.digest = x.digest ∧ w.peer ∉ x.taken ∧ w.peer = p ∧
      after x.first C.hold ≤ w.ready ∧ Quiet (took s k x w) u ∧ ((asked C s now p d salt held).2 = u ∨
        ∃ i < u.waiting.length, (asked C s now p d salt held).2 = turnAway C u now i) := by
  unfold asked; split
  · exact .inr (.inl rfl)
  · rename_i x k e
    obtain ⟨i, hi, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e, c⟩ := Option.map_eq_some_iff.1 e
    cases c
    extract_lets +onlyGivenNames prints
    split
    · exact .inl rfl
    · split
      · dsimp only; split; exacts [.inl rfl, .inr (.inl rfl)]
      · rename_i bits _ c
        extract_lets s₁
        obtain ⟨y, a, b⟩ := findIdx?_getElem hi
        rw [e] at a; cases a
        refine .inr (.inr ⟨k, x, ⟨p, x.slot, d, missing C salt (x.digests.zip bits) prints, max now (after x.first C.hold),
          (draw C s₁).2⟩, _, e, Eq.symm (by simpa using b), c, rfl, le_max_right .., .stepped _, ?_⟩)
        dsimp only; unfold queue; extract_lets s₂; split
        · rename_i i hi
          split
          · exact .inr ⟨i, List.mem_range.1 (List.mem_filter.1 ((lowest_of _ _).1 _ hi)).1, rfl⟩
          · exact .inl rfl
        · exact .inl rfl

theorem receive_cases (p : ℕ) (m : Bytes) : Quiet s (receive C s now p m) ∨
    (∃ subject frame d, Message.decode m C.size C.payload = some (.announce subject frame d) ∧
      Quiet (announced C (s.admit p) now p subject frame d).2 (receive C s now p m)) ∨
    ∃ d salt held, Message.decode m C.size C.payload = some (.ask d salt held) ∧
      Quiet (asked C (s.admit p) now p d salt held).2 (receive C s now p m) := by
  unfold receive; split
  · exact .inl (quiet_deliver ..)
  · extract_lets s₁
    have h₁ : Quiet s s₁ := .admit ..
    have last : ∀ r : Bool × State, Quiet r.2 (match r with
        | (fine, s₂) => if fine then s₂ else s₂.count fun c => { c with malformed := plus c.malformed 1 }) := by
      rintro ⟨b, t⟩; dsimp only; split; exacts [.refl t, .count ..]
    split
    · exact .inl h₁
    · cases e : Message.decode m C.size C.payload with
      | none => exact .inl (h₁.trans (last (false, s₁)))
      | some x =>
        cases x with
        | announce subject frame d =>
          exact .inr (.inl ⟨_, _, _, rfl, Quiet.trans (ite_keeps (quiet_heed ..) (.refl _)) (last (_, _))⟩)
        | ask d salt held => exact .inr (.inr ⟨_, _, _, rfl, last _⟩)
        | fill d parts => exact .inl ((h₁.trans (quiet_filled ..)).trans (last _))
        | refuse d => exact .inl ((h₁.trans (quiet_failed ..)).trans (last (true, _)))

theorem next_lt {i : ℕ} (h : next C s now = some i) : i < s.waiting.length ∧ (s.ask i).ready ≤ now := by
  unfold next at h; split at h
  · cases h
  · have := List.mem_filter.1 (least_mem _ _ h)
    exact ⟨List.mem_range.1 this.1, (of_decide_eq_true this.2).1⟩
theorem ask_mem {i : ℕ} (h : i < s.waiting.length) : s.ask i = s.waiting[i] := by
  simp [State.ask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem drained_eq : ∃ c, drained C s now = { s with cycle := c } := by
  unfold drained; split; exacts [⟨s.cycle, rfl⟩, ⟨_, rfl⟩]
theorem peer_modify (l : List Peer) (p q : ℕ) (f : Peer → Peer) :
    (l.modify p f).getD q {} = if q = p ∧ p < l.length then f (l.getD q {}) else l.getD q {} := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases c : p = q
  · subst c
    by_cases h : p < l.length
    · simp [h]
    · simp [h]
  · simp [c, Ne.symm c]

/-- The credit, mark and cycle of the asker after its ask i was answered or refused. -/
def purseAfter (C : Conf) (s : State) (i : ℕ) : ℕ × ℕ × ℕ :=
  let x := s.ask i
  match keptFor s x with
  | none => purse (s.peer x.peer)
  | some k =>
    (credit C s k x.peer - (if C.share.isSome ∧ pays C s k x.peer (x.missing.count true)
        then x.missing.count true * k.part * price C k x.peer else 0), s.earned,
      if sends C s k x.peer (x.missing.count true) x.toss then plus (cycleOf C s x.peer) 1 else (s.peer x.peer).cycle)
theorem answer_fields (i : ℕ) (hp : (s.ask i).peer < s.peers.length) :
    (answer C s now i).actions = s.actions ++ [.send (s.ask i).peer
      (((bill C s now i).map (·.message)).getD (Message.refuse (s.ask i).digest).encode)] ∧
    (answer C s now i).waiting = s.waiting.eraseIdx i ∧ (answer C s now i).kept = s.kept ∧
    (answer C s now i).wants = s.wants ∧ (answer C s now i).earned = s.earned ∧
    ∀ q, purse ((answer C s now i).peer q) = if q = (s.ask i).peer then purseAfter C s i else purse (s.peer q) := by
  unfold answer bill purseAfter
  extract_lets x c s₁ s₂
  obtain ⟨a, b, e⟩ : ∃ a b, s₂ = { s with waiting := s.waiting.eraseIdx i, cycle := a, outer := b } := by
    obtain ⟨a, e⟩ := drained_eq (C := C) (now := now) (if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c })
    unfold s₂; rw [e]; split <;> exact ⟨_, _, rfl⟩
  clear_value s₂; subst e
  have hp : x.peer < s.peers.length := hp
  cases keptFor s x with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, fun q => by
      dsimp only; split_ifs with c
      · subst c; rfl
      · rfl⟩
  | some k =>
    dsimp only [Option.filter]
    split
    · refine ⟨rfl, rfl, rfl, rfl, rfl, fun q => ?_⟩
      simp only [State.peer, State.onPeer, charge, peer_modify, List.length_modify, hp, and_true]
      split <;> rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, fun q => ?_⟩
      simp only [State.peer, State.onPeer, charge, refuse, State.emit, State.count, peer_modify, hp, and_true]
      split
      · rename_i c; subst c; rfl
      · rfl

theorem run_snoc (l : List Event) (e : Event) : run C (l ++ [e]) =
    ({ step C (run C l).1 e with actions := [] }, (run C l).2 ++ (step C (run C l).1 e).actions) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem run_actions (l : List Event) : (run C l).1.actions = [] := by
  induction l using List.reverseRecOn with
  | nil => simp [run, start]
  | append_singleton l e _ => rw [run_snoc]
theorem bills_snoc (l : List Event) (e : Event) : bills C (l ++ [e]) = bills C l ++ billsOf C (run C l).1 e := by
  simp only [bills, List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [List.getElem?_append_left hi, before, List.take_append_of_le_length hi.le, before]
  · simp [before]

end Refine.ChainRelay.Spec.Tally
