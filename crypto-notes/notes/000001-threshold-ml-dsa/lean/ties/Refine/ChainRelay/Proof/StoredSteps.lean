import Refine.ChainRelay.Proof.Bounded
/-! What is kept, remembered and offered came in with an event. -/
namespace Refine.ChainRelay.Spec
open List
variable {C : Conf} {s t : State} {now c : ℕ} {K : ℕ → Prop} {V : Bytes → Prop} {O : Bytes → Bytes → Prop}

/-- The sizes of kept certificates meet K, remembered votes meet V, offers meet O, and there are c peers at most. -/
structure Sized (K : ℕ → Prop) (V : Bytes → Prop) (O : Bytes → Bytes → Prop) (c : ℕ) (s : State) : Prop where
  kept : ∀ k ∈ s.kept, K k.held
  votes : ∀ p, ∀ v ∈ (s.peer p).votes, V v.message
  offers : ∀ x ∈ s.wants, ∀ o ∈ x.offers, O o.subject o.frame
  len : s.peers.length ≤ c

namespace Sized
theorem shrinks (h : Sized K V O c s) (g : Shrinks c s t) : Sized K V O c t := by
  refine ⟨fun k hk => ?_, fun p v hv => ?_, fun x hx o ho => ?_, g.len h.len⟩
  · obtain ⟨y, hy, e⟩ := mem_map.1 (g.kept.subset (mem_map_of_mem hk))
    exact (show y.held = k.held from congrArg (·.2.2) e) ▸ h.kept y hy
  · obtain ⟨y, hy, e⟩ := mem_map.1 ((g.peers p).1.subset (mem_map_of_mem hv))
    exact e ▸ h.votes p y hy
  · obtain ⟨y, hy, e⟩ := mem_map.1 (g.wants ▸ mem_map_of_mem (f := wantKey) hx)
    obtain ⟨u, hu, e⟩ := mem_map.1 ((show y.offers.map offerKey = x.offers.map offerKey from congrArg Prod.snd e) ▸
      mem_map_of_mem (f := offerKey) ho)
    have := h.offers y hy u hu
    simp only [offerKey, Prod.mk.injEq] at e
    rwa [e.2.1, e.2.2] at this
theorem markHeld (h : Sized K V O c s) (x : Slot) : Sized K V O c (markHeld s x) := by
  obtain ⟨_, _, e⟩ := markHeld_eq s x
  refine ⟨e ▸ h.kept, fun p v hv => ?_, fun y hy => ?_, by rw [e]; simpa using h.len⟩
  · rw [peer_markHeld] at hv; exact h.votes p v (mem_of_mem_filter hv)
  · rw [e] at hy; exact h.offers y (mem_of_mem_filter hy)
theorem entered (h : Sized K V O c s) (x : Slot) (m : Bytes) : Sized K V O c (entered C s now x m) := by
  have := (h.shrinks ((Shrinks.refl c s).thank (C := C) x m)).markHeld x
  exact ite_keeps this (this.shrinks ((Shrinks.refl c _).reach _))
theorem broadcast (h : Sized K V O c s) {m : Bytes}
    (hk : ∀ x ∈ readSubject m C.payload, ∀ heard k, cut C now x m heard = some k → K k.held) :
    Sized K V O c (broadcast C s now m).2 := by
  rcases broadcast_grows C s now m with e | ⟨x, hx, e | ⟨f, e⟩ | ⟨k, rest, r, e⟩⟩ <;> rw [e]
  · exact h
  · exact h.entered _ _
  · exact (h.entered _ _).shrinks ((Shrinks.refl c _).count f)
  have g := h.entered (C := C) (now := now) x.slot m
  refine ⟨fun y hy => ?_, g.votes, g.offers, g.len⟩
  have hy := mem_append.1 ((unexpired_suffix ..).subset hy)
  rcases recall_some r with ⟨i, old, ho, rfl, rfl⟩ | ⟨e', rfl⟩
  · exact hy.elim (fun hy => g.kept y (mem_of_mem_eraseIdx hy)) fun hy =>
      mem_singleton.1 hy ▸ g.kept old (mem_of_getElem? ho)
  · exact hy.elim (fun hy => g.kept y (mem_of_mem_filter hy)) fun hy => mem_singleton.1 hy ▸ hk x hx _ k e'
theorem vote (h : Sized K V O c s) {p : ℕ} {m : Bytes} (hv : ∀ x i, readSubject m C.payload = some x →
    readVarint m x.len = some (p, i) → (C.layout.part (m.drop i)).isSome → V m) : Sized K V O c (vote C s now p m) := by
  replace h := h.shrinks ((Shrinks.refl c s).heardOf (C := C) (now := now) p)
  unfold Spec.vote
  generalize heardOf C s now p = s at h
  rcases vote_grows C s now p m with e | ⟨x, e | ⟨i, v, e1, e2, e3, -, -, e4, e⟩⟩ <;> rw [e]
  · exact h
  · exact h.shrinks ((Shrinks.refl c s).counted _ _)
  have g := h.shrinks ((Shrinks.refl c s).counted (C := C) (now := now) p x.slot)
  refine ⟨g.kept, fun q u hu => ?_, g.offers, by simpa [remember, State.onPeer] using g.len⟩
  rw [remember, peer_changed] at hu
  split at hu
  · exact (mem_remember hu).elim (g.votes q u) fun e => e ▸ e4 ▸ hv x i e1 e2 e3
  · exact g.votes q u hu
theorem queue (h : Sized K V O c s) (x : Waiting) : Sized K V O c (queue C s now x) := by
  have g : Sized K V O c { s with waiting := s.waiting ++ [x] } := ⟨h.kept, h.votes, h.offers, h.len⟩
  unfold Spec.queue; dsimp only
  split
  · exact ite_keeps (g.shrinks ((Shrinks.refl c _).turnAway _)) g
  · exact g
theorem heard (h : Sized K V O c s) (l : Listed s) {o : Offer} (hp : o.peer < s.peers.length)
    (ho : O o.subject o.frame) (x : Slot) (due : ℕ) : Sized K V O c (trim C (listed s o x due) o.peer) := by
  obtain ⟨a, y, b, -, -, e3, e⟩ := listed_parts l o x due
  obtain ⟨-, -, g3, -, g5, g6, g7⟩ :=
    withdraw_all (p := o.peer) _ (listed s o x due) (l.listed hp x due) (by simpa [e, State.onPeer])
  unfold trim
  refine ⟨?_, fun q => ?_, fun z hz u hu => ?_, ?_⟩
  · rw [g3, e]; exact h.kept
  · rw [(g7 q).1, e, peer_changed]; split_ifs <;> exact h.votes q
  · obtain ⟨w, hw, hu⟩ := g6 z hz u hu
    have hw : w ∈ a ++ y.hear o due :: b := by rw [e] at hw; exact hw
    have sub : ∀ z, z ∈ a ∨ z ∈ b → z ∈ s.wants := fun z hz => by rcases e3 with e3 | ⟨e3, -⟩ <;> simp [e3] <;> tauto
    simp only [mem_append, mem_cons] at hw
    rcases hw with hw | rfl | hw
    · exact h.offers w (sub w (.inl hw)) u hu
    · rcases (hear_parts y o due).2.2 u hu with e' | ⟨v, hv, e'⟩ <;> simp only [offerKey, Prod.mk.injEq] at e' <;>
        rw [e'.2.1, e'.2.2]
      · exact ho
      · rcases e3 with e3 | ⟨-, e3⟩
        · exact h.offers y (by simp [e3]) v hv
        · simp [e3] at hv
    · exact h.offers w (sub w (.inr hw)) u hu
  · rw [g5, e]; simpa [State.onPeer] using h.len
theorem step (f : C.Fits) (inv : Inv C s) (h : Sized K V O c s) {e : Event} (he : e.Small) (hc : C.n ≤ c)
    (hp : e.peer < c)
    (hk : ∀ t m, e = .broadcast t m → ∀ x ∈ readSubject m C.payload, ∀ heard k, cut C t x m heard = some k → K k.held)
    (hv : ∀ m p x i, readSubject m C.payload = some x → readVarint m x.len = some (p, i) →
      (C.layout.part (m.drop i)).isSome → V m)
    (ho : ∀ subject frame y, readSubject subject C.payload = some y → y.len = subject.length →
      (C.layout.shape frame).isSome → O subject frame) : Sized K V O c (step C s e) := by
  cases e with
  | broadcast now m => exact h.broadcast (hk now m rfl)
  | vote now p m => exact h.vote (hv m p)
  | receive now p m =>
    obtain ⟨u, g, rfl | ⟨t, x, g', -, -, rfl⟩ | ⟨subject, frame, digest, shape, x, e, hs, hn, rfl⟩⟩ :=
      receive_grows C s now (c := c) hp m
    · exact h.shrinks g
    · exact ((h.shrinks g').queue x).shrinks g
    · have g' := ((Shrinks.refl c s).admit hp).noted (C := C) (now := now) p x
      obtain ⟨-, -, -, y, e1, e2⟩ := decode_fields e
      exact ((h.shrinks g').heard (inv.2.shrinks g').listed (o := { peer := p, subject, frame, digest, shape })
        (hn.trans_le ((inv.1.admit he.1).noted hn x).peers.1) (ho _ _ y e1 e2 (by simp [hs])) x _).shrinks g
  | block now p b => exact h.shrinks ((Shrinks.refl c s).block hp b)
  | unplayed now p m => exact h.shrinks ((Shrinks.refl c s).unplayed p m)
  | tick now => exact h.shrinks (Shrinks.tick f hc inv.1)
  | counts => exact h.shrinks (Shrinks.refl c s).same
end Sized

theorem sized_run (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) (hc : C.n ≤ c)
    (hp : ∀ e ∈ events, e.peer < c)
    (hk : ∀ t m, .broadcast t m ∈ events → ∀ x ∈ readSubject m C.payload, ∀ heard k,
      cut C t x m heard = some k → K k.held)
    (hv : ∀ m p x i, readSubject m C.payload = some x → readVarint m x.len = some (p, i) →
      (C.layout.part (m.drop i)).isSome → V m)
    (ho : ∀ subject frame y, readSubject subject C.payload = some y → y.len = subject.length →
      (C.layout.shape frame).isSome → O subject frame) : Sized K V O c (run C events).1 := by
  have e : ∀ p, (start C).peer p = {} := fun p =>
    forall_getD (P := (· = ({} : Peer))) (fun _ h => (mem_replicate.1 h).2) rfl p
  refine (foldl_keeps (P := fun r : State × List Action => Inv C r.1 ∧ Sized K V O c r.1) (fun r e he hr =>
    ⟨(hr.1.step f (h e he)).actions [], (hr.2.step f hr.1 (h e he) hc (hp e he) (fun t m e' => hk t m (e' ▸ he)) hv
      ho).shrinks (Shrinks.refl c _).same⟩) _ ⟨inv_start f, ?_⟩).2
  exact ⟨by simp [start], by simp [e], by simp [start], by simpa [start] using hc⟩

end Refine.ChainRelay.Spec
