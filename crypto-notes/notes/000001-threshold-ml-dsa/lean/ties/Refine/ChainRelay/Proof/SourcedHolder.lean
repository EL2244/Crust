import Refine.ChainRelay.Proof.SourcedBase
/-! Rules 1, 2, 6, 7 and 10 keep the sources. -/
namespace Refine.ChainRelay.Spec.Src
variable {C : Conf} {G : Grounds} {s : State} {now : ℕ}

theorem mem_unexpired {l : List Kept} {k : Kept} (h : k ∈ unexpired C now l) : k ∈ l := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    unfold unexpired at h
    split at h
    exacts [List.mem_cons_of_mem _ (ih h), h]

namespace From
theorem reach (h : From G s) (v : ℕ) : From G (reach C s now v) := by
  unfold Spec.reach
  split
  · exact h
  split <;> exact ⟨h.wants, h.peers, h.kept, h.actions⟩
theorem replay (h : From G s) : From G (replay s) := by
  refine ⟨h.wants, h.map fun p y hy => ?_, h.kept, fun a ha => ?_⟩
  · split
    · exact hy
    · have : cores { y with votes := y.votes.map fun v => if owes s v then { v with early := false } else v } =
          cores y := by
        simp only [cores, List.map_map]
        refine List.map_congr_left fun v _ => ?_
        simp only [Function.comp]; split <;> rfl
      rwa [this]
  · rcases List.mem_append.1 ha with ha | ha
    · exact h.actions a ha
    · obtain ⟨⟨y, i⟩, hy, ha⟩ := List.mem_flatMap.1 ha
      dsimp only at ha
      split at ha
      · cases ha
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
        have e : s.peer i = y := by simp [State.peer, List.mem_zipIdx_iff_getElem?.1 hy]
        exact G.replay i _ (core v) (h.peers i) (e ▸ List.mem_map_of_mem (List.mem_of_mem_filter hv))
theorem unplayed (h : From G s) (p : ℕ) (m : Bytes) : From G (unplayed s now p m) := by
  unfold Spec.unplayed
  split
  · exact h
  · rename_i k _
    have := h.onPeer p (f := (·.onVote k fun v => { v with early := true })) fun y hy => by
      rw [cores_onVote]; exacts [hy, fun _ => rfl]
    exact ⟨this.wants, this.peers, this.kept, this.actions⟩
theorem thank (h : From G s) (x : Slot) (m : Bytes) : From G (thank C s x m) := by
  unfold Spec.thank
  split
  exacts [h.mark _ _, h]
theorem markHeld (l : G.Loose) (h : From G s) (x : Slot) : From G (markHeld s x) := by
  have key : ∀ t, From G t →
      From G { t with wants := t.wants.filter (!x.covers ·.slot), peers := t.peers.map (·.forget x) } := fun t ht =>
    ⟨fun y hy => ht.wants y (List.mem_of_mem_filter hy),
      ht.map fun p y hy => l p _ _ (List.map_subset _ (List.filter_subset_self _)) hy, ht.kept, ht.actions⟩
  unfold Spec.markHeld
  apply key
  split
  · exact ⟨h.wants, h.peers, h.kept, h.actions⟩
  split
  exacts [h, ⟨h.wants, h.peers, h.kept, h.actions⟩]
theorem expire (h : From G s) : From G (expire C s now) :=
  ⟨h.wants, h.peers, fun k hk => h.kept k (mem_unexpired hk), h.actions⟩
theorem announce (h : From G s) {k : Kept} (hk : G.K k.announce k.message) : From G (announce C s now k) := by
  refine expire ⟨h.wants, h.peers, fun y hy => ?_, fun a ha => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact h.kept y hy
    · rw [List.mem_singleton.1 hy]; exact hk
  · rcases List.mem_append.1 ha with ha | ha
    · exact h.actions a ha
    · rw [List.mem_singleton.1 ha]; exact G.broadcast _ _ hk
theorem recalled (h : From G s) {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} {rest : List Kept}
    (he : ∀ k ∈ cut C now x m heard, G.K k.announce k.message)
    (e : Spec.recall C s now x m heard = some (k, rest)) : G.K k.announce k.message ∧ ∀ y ∈ rest, y ∈ s.kept := by
  unfold Spec.recall at e
  split at e
  · rename_i old i e'
    cases e
    obtain ⟨j, -, e'⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨y, hy, e'⟩ := Option.map_eq_some_iff.1 e'
    cases e'
    exact ⟨h.kept old (List.mem_of_getElem? (Option.filter_eq_some_iff.1 hy).1), fun y hy => List.mem_of_mem_eraseIdx hy⟩
  · obtain ⟨new, hn, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨he _ hn, fun y hy => List.mem_of_mem_filter hy⟩
theorem broadcast (l : G.Loose) (h : From G s) {m : Bytes}
    (he : ∀ x ∈ readSubject m C.payload, x.epoch = C.epoch → ∀ heard, ∀ k ∈ cut C now x m heard, G.K k.announce k.message) :
    From G (broadcast C s now m).2 := by
  unfold Spec.broadcast
  split
  · exact h
  rename_i x hx
  split
  · exact h
  have h1 := (h.thank (C := C) x.slot m).markHeld l x.slot
  have h2 : From G (if x.slot.kind = .notarize then Spec.markHeld (Spec.thank C s x.slot m) x.slot
      else Spec.reach C (Spec.markHeld (Spec.thank C s x.slot m) x.slot) now x.slot.view) := by
    split
    exacts [h1, h1.reach _]
  dsimp only
  generalize (if x.slot.kind = .notarize then _ else _ : State) = t at h2 ⊢
  split
  · exact h2
  split
  · rename_i k rest e
    obtain ⟨a, b⟩ := h2.recalled (he x (Option.filter_eq_some_iff.1 hx).1 (of_decide_eq_true (Option.filter_eq_some_iff.1 hx).2) _) e
    exact (h2.setKept fun y hy => h2.kept y (b y hy)).announce a
  · dsimp only; exact h2.count _
theorem vote (l : G.Loose) (h : From G s) {p : ℕ} {m : Bytes}
    (he : ∀ x ∈ readSubject m C.payload, ∀ i part cs, readVarint m x.len = some (p, i) → G.V p cs →
      G.V p (cs ++ [(m, m.take x.len, part, C.partDigest part)])) : From G (vote C s now p m) := by
  replace h : From G (heardOf C s now p) := by
    unfold heardOf; split
    exacts [h.onPeer p fun _ hy => hy, h]
  unfold Spec.vote readVote
  generalize heardOf C s now p = s at h
  split
  · exact h
  rename_i x signer i e
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  split
  · exact h
  rename_i hc
  obtain rfl : signer = p := by by_contra hn; exact hc (.inr (.inl hn))
  have h1 : From G (if C.me = some signer then Spec.reach C s now x.slot.view else s) := by
    split
    exacts [h.reach _, h]
  dsimp only
  generalize (if C.me = some signer then _ else _ : State) = t at h1 ⊢
  split
  · exact h1
  split
  · exact h1
  rename_i part _
  refine h1.onPeer signer fun y hv => l _ _ _ ?_ (he x hy i part _ hz hv)
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  dsimp only at hv
  have key : ∀ u, v ∈ y.votes ++ [u] → core v ∈ cores y ++ [core u] := fun u hu => by
    simpa only [cores, List.map_append, List.map_cons, List.map_nil] using List.mem_map_of_mem (f := core) hu
  split at hv
  exacts [key _ (List.mem_of_mem_eraseP hv), key _ hv]
theorem turnAway (h : From G s) (i : ℕ) : From G (turnAway C s now i) := (h.waiting _).drained.refuse _ _
theorem queue (h : From G s) (x : Waiting) : From G (queue C s now x) := by
  unfold Spec.queue
  dsimp only
  split
  · split
    exacts [(h.waiting _).turnAway _, h.waiting _]
  · exact h.waiting _
theorem asked (h : From G s) (p : ℕ) (d salt held : Bytes) : From G (asked C s now p d salt held).2 := by
  unfold Spec.asked
  split
  · exact h.refuse _ _
  rename_i x k e
  dsimp only
  split
  · exact h
  split
  · dsimp only
    split
    exacts [h, h.refuse _ _]
  dsimp only
  refine (h.setKept fun y hy => ?_).stepped.queue _
  obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  exacts [h.kept y hy, h.kept x (List.mem_of_getElem? hz)]
theorem answer (h : From G s) (i : ℕ) : From G (answer C s now i) := by
  unfold Spec.answer
  dsimp only
  have h2 : From G (Spec.drained C (if (s.ask i).peer < C.n
      then { s with waiting := s.waiting.eraseIdx i, cycle := cycleOf C s (s.ask i).peer }
      else { s with waiting := s.waiting.eraseIdx i, outer := cycleOf C s (s.ask i).peer }) now) := by
    apply drained
    split <;> exact ⟨h.wants, h.peers, h.kept, h.actions⟩
  generalize Spec.drained C _ now = t at h2 ⊢
  split
  · exact h2.refuse _ _
  rename_i k _
  have h3 : From G (charge C t k (s.ask i).peer ((s.ask i).missing.count true)) := h2.onPeer _ fun _ hy => hy
  split
  · have h4 := h3.onPeer (s.ask i).peer (f := fun y => { y with cycle := plus (cycleOf C s (s.ask i).peer) 1 })
      fun _ hy => hy
    exact ⟨h4.wants, h4.peers, h4.kept, (h.emit (G.send _ _)).actions⟩
  · exact h3.refuse _ _
theorem serve (h : From G s) : From G (serve C s now) := by
  unfold Spec.serve
  generalize s.waiting.length = n
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    unfold serveOne
    split
    exacts [h.answer _, h]
end From

end Refine.ChainRelay.Spec.Src
