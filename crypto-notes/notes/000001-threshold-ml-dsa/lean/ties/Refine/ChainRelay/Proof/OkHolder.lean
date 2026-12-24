import Refine.ChainRelay.Proof.OkBase
/-! The steps of the holder keep the parts of the state fitting. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

theorem ok_start (f : C.Fits) : Ok C (start C) := by
  have := f.n
  refine ⟨by simp [start]; omega, by simp [start], by simp [start], by simp [start], ?_, ?_, by simp [start]⟩ <;>
    simp +contextual [start, List.mem_replicate]
theorem Ok.actions (h : Ok C s) (a : List Action) : Ok C { s with actions := a } :=
  h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.emit (h : Ok C s) (a : Action) : Ok C (s.emit a) := h.actions _
theorem Ok.count (h : Ok C s) (f : Counts → Counts) : Ok C (s.count f) := h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.admit (h : Ok C s) {p : ℕ} (hp : p < 2 ^ 32) : Ok C (s.admit p) := by
  have hl := h.peers
  have each : ∀ y ∈ (s.admit p).peers, (∀ v ∈ y.votes, v.Ok C) ∧ y.mark ≤ s.earned := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.each y hy
    · rw [(List.mem_replicate.1 hy).2]; simp
  refine ⟨?_, h.wants, h.kept, fun x hx => ?_, fun y hy => (each y hy).1, fun y hy => (each y hy).2, h.earned⟩
  · simp only [State.admit, List.length_append, List.length_replicate]; omega
  · have := h.waiting x hx
    simp only [State.admit, List.length_append]; exact ⟨by omega, this.2⟩
theorem Ok.mark (h : Ok C s) (p step : ℕ) : Ok C (s.mark p step) := h.onPeer p fun _ => id
theorem Ok.stepped (h : Ok C s) : Ok C s.stepped := h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.refuse (h : Ok C s) (p : ℕ) (d : Bytes) : Ok C (refuse s p d) := (h.emit _).count _
theorem Ok.drained (h : Ok C s) : Ok C (drained C s now) := by
  unfold Spec.drained; split
  · exact h
  · exact h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.reach (h : Ok C s) (v : ℕ) : Ok C (reach C s now v) := by
  unfold Spec.reach; split_ifs
  · exact h
  all_goals exact h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.replay (h : Ok C s) : Ok C (replay s) := by
  refine (h.withPeers (l := (Spec.replay s).peers) (by simp [Spec.replay]) ?_).of rfl rfl h.wants h.kept fun _ => id
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  split
  · exact h.each x hx
  · refine ⟨fun v hv => ?_, h.marks x hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    split <;> exact h.votes x hx u hu
theorem Ok.onVote (h : Ok C s) (p k : ℕ) {f : Vote → Vote} (hf : ∀ v, v.Ok C → (f v).Ok C) :
    Ok C (s.onPeer p (·.onVote k f)) := h.onPeer p fun _ hy => ⟨forall_modify hy.1 fun v _ => hf v, hy.2⟩
theorem Ok.unplayed (h : Ok C s) (p : ℕ) (m : Bytes) : Ok C (unplayed s now p m) := by
  unfold Spec.unplayed; split
  · exact h
  · exact (h.onVote p _ (f := fun v => { v with early := true }) fun _ => id).of rfl rfl h.wants h.kept fun _ => id
theorem Ok.thank (h : Ok C s) (x : Slot) (m : Bytes) : Ok C (thank C s x m) := by
  unfold Spec.thank; split
  · exact h.mark _ _
  · exact h
theorem markHeld_eq (s : State) (x : Slot) : ∃ fin held, markHeld s x = { s with
    finalized := fin, held, wants := s.wants.filter (!x.covers ·.slot), peers := s.peers.map (·.forget x) } := by
  unfold markHeld; split_ifs <;> exact ⟨_, _, rfl⟩
theorem Ok.markHeld (h : Ok C s) (x : Slot) : Ok C (markHeld s x) := by
  obtain ⟨_, _, e⟩ := markHeld_eq s x
  rw [e]
  refine (h.withPeers (l := s.peers.map (·.forget x)) (by simp) ?_).of rfl rfl
    (fun y hy => h.wants y (List.mem_of_mem_filter hy)) h.kept fun _ => id
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact ⟨fun v hv => h.votes z hz v (List.mem_of_mem_filter hv), h.marks z hz⟩
theorem unexpired_suffix (C : Conf) (now : ℕ) : ∀ l, unexpired C now l <:+ l
  | [] => List.suffix_refl _
  | k :: l => by
    unfold unexpired; split
    · exact (unexpired_suffix C now l).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _
theorem Ok.expire (h : Ok C s) : Ok C (expire C s now) :=
  h.of rfl rfl h.wants (fun k hk => h.kept k ((unexpired_suffix ..).subset hk)) fun _ => id

theorem arranged_le (f : C.Fits) {b a : Bytes} {c : Bool} (h : arranged C b = some (a, c)) (hb : b.length < 2 ^ 32) :
    a.length ≤ 2 ^ 40 := by
  simp only [arranged, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, -, h⟩ := h
  split at h
  · cases x with
    | none => obtain ⟨rfl, -⟩ : b = a ∧ _ := by simpa using h
              omega
    | some x => obtain ⟨rfl, -⟩ : x = a ∧ _ := by simpa using h
                exact f.layout.arrange b x hx hb
  · cases h
/-- What cut gives, step by step. -/
theorem cut_some {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    ∃ body copied frame sh, arranged C (m.drop x.len) = some (body, copied) ∧ C.layout.frame body = some frame ∧
      C.layout.shape frame = some sh ∧ body.length = sh.head + sh.signers.length * sh.part + sh.tail ∧
      k.parts = (body.drop sh.head).take (sh.signers.length * sh.part) ∧ k.part = sh.part ∧
      k.digests = (pieces k.parts sh.signers.length sh.part).map C.partDigest ∧
      k.digest = C.hash (listInput (m.take x.len) frame k.digests) ∧ k.slot = x.slot ∧ k.message = m ∧
      k.taken = [] ∧ k.heard = heard := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨body, copied⟩, h1, frame, h2, sh, h3, _, h4, h5⟩ := h
  obtain rfl := Option.some.inj h5
  simp only [guard, Option.pure_def, Option.failure_eq_none] at h4
  split at h4
  · exact ⟨body, copied, frame, sh, h1, h2, h3, (‹_ ∧ _›).1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h4
theorem cut_ok (f : C.Fits) {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k)
    (hm : m.length < 2 ^ 32) (hn : heard.Nodup) (hl : ∀ p ∈ heard, p < C.n) : k.Ok C := by
  obtain ⟨body, copied, frame, sh, h1, -, h3, h4, h5, h6, h7, h8, -, h9, h10, h11⟩ := cut_some h
  have hb := arranged_le f h1 (by simp; omega)
  have hp : k.parts.length = sh.signers.length * sh.part := by rw [h5]; simp; omega
  have hd : k.digests.length = sh.signers.length := by rw [h7]; simp [pieces]
  exact ⟨by rw [hp, hd, h6], h9 ▸ hm, by omega, hd ▸ (f.layout.shape _ _ h3).2.1, h8 ▸ f.hash _, by simp [h10],
    h11 ▸ hn, h11 ▸ hl⟩
theorem Ok.announcers (h : Ok C s) (x : Slot) : (announcers s x).Nodup ∧ ∀ p ∈ announcers s x, p < C.n := by
  unfold Spec.announcers
  cases e : s.wants.find? (·.slot = x) with
  | none => simp
  | some w =>
    have := h.wants w (List.mem_of_find?_eq_some e)
    refine ⟨this.2.1, fun p hp => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    exact (this.1 o ho).1
/-- What recall gives: a repeat taken out of the store, or a new certificate. -/
theorem recall_some {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} {rest : List Kept}
    (h : Spec.recall C s now x m heard = some (k, rest)) :
    (∃ i old, s.kept[i]? = some old ∧ k = { old with repeated := true } ∧ rest = s.kept.eraseIdx i) ∨
    (cut C now x m heard = some k ∧ rest = s.kept.filter fun o => o.slot ≠ k.slot ∧ o.digest ≠ k.digest) := by
  unfold Spec.recall at h
  split at h
  · rename_i old i e
    obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 e
    cases e; cases h
    exact .inl ⟨_, _, (Option.filter_eq_some_iff.1 ho).1, rfl, rfl⟩
  · obtain ⟨new, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact .inr ⟨e, rfl⟩
theorem Ok.broadcast (f : C.Fits) (h : Ok C s) {m : Bytes} (hm : m.length < 2 ^ 32) : Ok C (broadcast C s now m).2 := by
  unfold Spec.broadcast
  split
  · exact h
  rename_i x _
  split
  · exact h
  have h1 : Ok C (if x.slot.kind = .notarize then Spec.markHeld (Spec.thank C s x.slot m) x.slot
      else Spec.reach C (Spec.markHeld (Spec.thank C s x.slot m) x.slot) now x.slot.view) := by
    split
    · exact (h.thank _ _).markHeld _
    · exact ((h.thank _ _).markHeld _).reach _
  dsimp only
  generalize (if x.slot.kind = .notarize then _ else _ : State) = t at h1 ⊢
  split
  · exact h1
  split
  · rename_i k rest e
    have hk : k.Ok C ∧ ∀ y ∈ rest, y.Ok C := by
      rcases recall_some e with ⟨i, old, ho, rfl, rfl⟩ | ⟨e', rfl⟩
      · exact ⟨h1.kept old (List.mem_of_getElem? ho), fun y hy => h1.kept y (List.mem_of_mem_eraseIdx hy)⟩
      · exact ⟨cut_ok f e' hm (h.announcers _).1 (h.announcers _).2, fun y hy => h1.kept y (List.mem_of_mem_filter hy)⟩
    refine Ok.expire ⟨h1.peers, h1.wants, fun y hy => ?_, h1.waiting, h1.votes, fun y hy => ?_, min_le_right ..⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hk.2 y hy
      · obtain ⟨a, b, c, d, e, -, g⟩ := hk.1
        rw [List.mem_singleton.1 hy]; exact ⟨a, b, c, d, e, List.nodup_nil, g⟩
    · exact (h1.marks y hy).trans (le_min (Nat.le_add_right ..) h1.earned)
  · dsimp only; exact h1.count _
theorem mem_remember {n : ℕ} {l : List Vote} {u v : Vote} {q : Vote → Bool}
    (h : v ∈ if n < l.length + 1 then (l ++ [u]).eraseP q else l ++ [u]) : v ∈ l ∨ v = u := by
  split at h
  · simpa using List.mem_of_mem_eraseP h
  · simpa using h
theorem Ok.readVote (f : C.Fits) (h : Ok C s) (p : ℕ) {m : Bytes} (hm : m.length < 2 ^ 32) :
    Ok C (readVote C s now p m) := by
  unfold Spec.readVote
  split
  · exact h
  rename_i x signer i _
  split
  · exact h
  have h1 : Ok C (if C.me = some p then Spec.reach C s now x.slot.view else s) := by
    split
    · exact h.reach _
    · exact h
  dsimp only
  generalize (if C.me = some p then _ else _ : State) = t at h1 ⊢
  split
  · exact h1
  split
  · exact h1
  rename_i part e
  have hp := f.layout.part _ _ e
  refine h1.onPeer p fun y hy => ⟨fun v hv => ?_, hy.2⟩
  rcases mem_remember hv with hv | rfl
  · exact hy.1 v hv
  · exact ⟨rfl, by simp at hp; dsimp only; omega, hm⟩

theorem Ok.heardOf (h : Ok C s) (p : ℕ) : Ok C (heardOf C s now p) := by
  unfold Spec.heardOf
  split
  · exact h.onPeer p fun _ => id
  · exact h
theorem Ok.vote (f : C.Fits) (h : Ok C s) (p : ℕ) {m : Bytes} (hm : m.length < 2 ^ 32) : Ok C (vote C s now p m) :=
  (h.heardOf p).readVote f p hm
theorem Ok.withKept (h : Ok C s) {l : List Kept} (hl : ∀ k ∈ l, k.Ok C) : Ok C { s with kept := l } :=
  h.of rfl rfl h.wants hl fun _ => id
theorem Ok.eraseAsk (h : Ok C s) (i : ℕ) : Ok C { s with waiting := s.waiting.eraseIdx i } :=
  h.of rfl rfl h.wants h.kept fun _ => List.mem_of_mem_eraseIdx
theorem Ok.turnAway (h : Ok C s) (i : ℕ) : Ok C (turnAway C s now i) := (h.eraseAsk i).drained.refuse _ _
theorem Ok.queue (h : Ok C s) {x : Waiting}
    (hx : x.peer < s.peers.length ∧ x.missing.length ≤ 2 ^ 17 ∧ x.digest.length = C.size) : Ok C (queue C s now x) := by
  have h1 : Ok C { s with waiting := s.waiting ++ [x] } :=
    ⟨h.peers, h.wants, h.kept, fun y hy => (List.mem_append.1 hy).elim (h.waiting y) (List.mem_singleton.1 · ▸ hx),
      h.votes, h.marks, h.earned⟩
  unfold Spec.queue; dsimp only
  split
  · split
    · exact h1.turnAway _
    · exact h1
  · exact h1
theorem length_missing (salt : Bytes) : ∀ (l : List (Bytes × Bool)) (prints : Bytes),
    (missing C salt l prints).length = l.length
  | [], _ => rfl
  | (_, true) :: l, _ => by simp [missing, length_missing salt l]
  | (_, false) :: l, _ => by simp [missing, length_missing salt l]
theorem Ok.asked (h : Ok C s) {p : ℕ} (hp : p < s.peers.length) {d : Bytes} (hd : d.length = C.size) (salt held : Bytes) :
    Ok C (asked C s now p d salt held).2 := by
  unfold Spec.asked
  split
  · exact h.refuse _ _
  rename_i x k e
  obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  have hx := h.kept x (List.mem_of_getElem? ho)
  dsimp only
  split
  · exact h
  split
  · split
    · exact h
    · exact h.refuse _ _
  rename_i hn
  refine Ok.queue (Ok.stepped (h.withKept (forall_set h.kept ?_))) ⟨hp, ?_, by exact hd⟩
  · obtain ⟨a, b, c, d, e, g, i⟩ := hx
    refine ⟨a, b, c, d, e, ?_, i⟩
    simpa [add, hn] using nodup_add g p
  · have := hx.2.2.2.1
    simp only [length_missing, List.length_zip]; omega
theorem Ok.answer (h : Ok C s) (i : ℕ) : Ok C (answer C s now i) := by
  have h1 : ∀ c, Ok C (Spec.drained C (if (s.ask i).peer < C.n then { s with waiting := s.waiting.eraseIdx i, cycle := c }
      else { s with waiting := s.waiting.eraseIdx i, outer := c }) now) := fun c => by
    refine Ok.drained ?_
    split <;> exact h.of rfl rfl h.wants h.kept fun _ => List.mem_of_mem_eraseIdx
  have h2 : ∀ {t : State}, Ok C t → ∀ k p c, Ok C (charge C t k p c) := fun ht k p c =>
    ht.onPeer p fun _ hy => ⟨hy.1, le_rfl⟩
  unfold Spec.answer
  dsimp only
  split
  · exact (h1 _).refuse _ _
  split
  · have h3 := (h2 (h1 (cycleOf C s (s.ask i).peer)) ‹Kept› (s.ask i).peer ((s.ask i).missing.count true)).onPeer
      (s.ask i).peer (f := fun y => { y with cycle := plus (cycleOf C s (s.ask i).peer) 1 }) fun _ => id
    exact h3.of rfl rfl h3.wants h3.kept fun _ => id
  · exact (h2 (h1 _) _ _ _).refuse _ _
theorem Ok.serve (h : Ok C s) : Ok C (serve C s now) :=
  iterate_keeps (P := Ok C) (fun t ht => by
    unfold serveOne; split
    · exact ht.answer _
    · exact ht) _ _ h

end Refine.ChainRelay.Spec
