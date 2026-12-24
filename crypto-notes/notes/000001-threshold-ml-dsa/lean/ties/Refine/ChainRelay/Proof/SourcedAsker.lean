import Refine.ChainRelay.Proof.SourcedHolder
/-! Rules 3, 8 and 9 keep the sources. -/
namespace Refine.ChainRelay.Spec.Src
variable {C : Conf} {G : Grounds} {s : State} {now : ℕ}

theorem Grounds.blocked {x : Want} (h : G.want x) (p : ℕ) : G.want (x.blocked now p) := by
  unfold Want.blocked
  dsimp only
  split <;> exact h
theorem Grounds.hear {x : Want} (h : G.want x) {o : Offer} (ho : G.offer o) (due : ℕ) :
    G.want (x.hear o due) := by
  unfold Want.hear
  dsimp only
  split
  · refine Grounds.onOffer h fun old hold => ?_
    split
    exacts [hold, ho]
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [h y hy, List.mem_singleton.1 hy ▸ ho]

namespace From
theorem deliver (h : From G s) {p : ℕ} {m : Bytes} (hm : G.A (.deliver p m)) : From G (deliver C s now p m) := by
  unfold Spec.deliver
  refine emit ?_ hm
  split
  · exact h.admit p
  split
  exacts [(h.admit p).mark _ _, (h.admit p).onWant _ fun _ hy => hy]
theorem block (l : G.Loose) (h : From G s) (p : ℕ) (b : Bool) : From G (block C s now p b) := by
  unfold Spec.block
  have h1 := (h.admit p).onPeer p (f := fun x => { x with blocked := b }) fun _ hy => hy
  dsimp only
  split
  · exact h1
  have h2 := h1.onPeer p (f := fun x => { x with votes := x.votes.filter (now < ·.pinned) })
    fun _ hy => l p _ _ (List.map_subset _ (List.filter_subset_self _)) hy
  have key : ∀ t, From G t → From G { t with wants := t.wants.map (·.blocked now p) } := fun t h3 => by
    refine ⟨fun x hx => ?_, h3.peers, h3.kept, h3.actions⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact Grounds.blocked (h3.wants y hy) p
  exact key _ (h2.waiting _).drained
theorem join (h : From G s) (x : Slot) : From G (join s x).2 := by
  unfold Spec.join
  split
  · exact h
  refine ⟨fun y hy => ?_, h.peers, h.kept, h.actions⟩
  rcases mem_insertIdx hy with rfl | hy
  · intro o ho; cases ho
  · exact h.wants y hy
theorem withdraw (h : From G s) (p : ℕ) (x : Slot) : From G (withdraw s p x) := by
  unfold Spec.withdraw
  have h1 := h.onPeer p (f := fun y => { y with announced := y.announced.filter (· ≠ x) }) fun _ hy => hy
  dsimp only
  split
  · exact h1
  rename_i w _
  split
  · exact foldl (fun _ _ ht => ht.mark _ _) _
      ⟨fun y hy => h.wants y (List.mem_of_mem_eraseIdx hy), h1.peers, h1.kept, h1.actions⟩
  · exact h1.onWant w fun _ _ o ho => h.want w o (List.mem_of_mem_filter ho)
theorem trim (h : From G s) (p : ℕ) : From G (trim C s p) := foldl (fun _ _ ht => ht.withdraw p _) _ h
theorem announced (h : From G s) {p : ℕ} {subject frame digest : Bytes}
    (he : ∀ sh ∈ C.layout.shape frame, G.O p subject frame digest sh) :
    From G (announced C s now p subject frame digest).2 := by
  unfold Spec.announced
  split
  · exact h
  rename_i x shape e
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨sh, hs, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  split
  · exact h
  extract_lets s₁ s₂ s₃
  have h1 : From G s₁ := h.onPeer p fun _ hy => hy
  have h2 : From G s₂ := (h1.waiting _).drained
  have h3 : From G s₃ := by
    unfold s₃
    split
    · refine h2.setKept fun y hy => ?_
      rcases mem_modify hy with hy | ⟨z, hz, rfl⟩
      exacts [h2.kept y hy, h2.kept z (List.mem_of_getElem? hz)]
    · exact h2
  clear_value s₃
  split
  · exact h3
  dsimp only
  refine trim (onPeer (onWant (h3.join _) _ fun y hy => ?_) p fun _ hy => ?_) p
  · exact Grounds.hear hy (by exact he _ hs) _
  · exact hy
theorem heed (h : From G s) {p : ℕ} (shown : ∀ a m, G.K a m → G.A (.deliver p m)) : From G (heed C s now p) := by
  unfold Spec.heed
  dsimp only
  split
  · rename_i k e
    exact (onPeer (h.turn _) p (f := fun y => { y with heard := after now C.timeout }) fun _ hy => hy).emit
      (shown _ _ (h.kept k (List.mem_of_getLast? (Option.filter_eq_some_iff.1 e).1)))
  · exact h.turn _
theorem failed (h : From G s) (p : ℕ) (d : Bytes) : From G (failed s now p d) := by
  unfold Spec.failed
  split
  · exact h
  rename_i w k _
  have h1 := h.onWant w (f := (·.onOffer k fun o => { o with opened := none, running := false }))
    fun _ hy => Grounds.onOffer hy fun _ ho => ho
  dsimp only
  split
  · exact h1
  split
  exacts [(h1.mark _ _).onWant _ fun _ hy => hy, h1.mark _ _]
end From

/-- The offer of an open ask is one of the slot's offers, from the peer that was asked. -/
theorem openAsk_offer {p w k : ℕ} {d : Bytes} (e : openAsk s p d = some (w, k)) :
    (s.want w).offer k ∈ (s.want w).offers ∧ ((s.want w).offer k).peer = p := by
  obtain ⟨slot, -, e⟩ := List.exists_of_findSome?_eq_some e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨w', -, k', hk, e⟩ := e
  cases e
  obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
  refine ⟨offer_mem hl, ?_⟩
  simp only [Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact (of_decide_eq_true hp).1

namespace From
theorem filled (h : From G s) {p : ℕ} {d sent : Bytes}
    (he : ∀ w, ∀ o ∈ (s.want w).offers, o.peer = p → ∀ bits ∈ readBits sent o.shape.signers.length,
      ∀ parts ∈ gather C s o.subject o.shape.part (o.shape.signers.zip bits)
        (sent.drop ((o.shape.signers.length + 7) / 8)), ∀ m ∈ rebuild C o parts, G.A (.deliver p m)) : From G (filled C s now p d sent).2 := by
  unfold Spec.filled
  split
  · exact h
  rename_i w k e
  dsimp only
  split
  · exact h.failed _ _
  rename_i bits hb
  split
  · exact h.failed _ _
  rename_i parts hp
  split
  · exact h.failed _ _
  rename_i m hm
  obtain ⟨h1, h2⟩ := openAsk_offer e
  dsimp only
  have h3 := he w _ h1 h2 bits (Option.filter_eq_some_iff.1 hb).1 parts hp m hm
  have h4 := h.onWant w (f := (·.onOffer k fun y => { y with opened := none, running := false, answer := some (C.hash m) }))
    fun _ hy => Grounds.onOffer hy fun _ ho => ho
  exact (h4.count _).deliver h3
theorem receive (h : From G s) {p : ℕ} {m : Bytes} (whole : ¬isRelay m → G.A (.deliver p m))
    (heard : ∀ subject frame digest, Message.decode m C.size C.payload = some (.announce subject frame digest) →
      ∀ sh ∈ C.layout.shape frame, G.O p subject frame digest sh)
    (shown : ∀ subject frame digest, Message.decode m C.size C.payload = some (.announce subject frame digest) → p < C.n →
      ∀ a m, G.K a m → G.A (.deliver p m))
    (built : ∀ d sent, Message.decode m C.size C.payload = some (.fill d sent) →
      ∀ w, ∀ o ∈ (s.want w).offers, o.peer = p → ∀ bits ∈ readBits sent o.shape.signers.length,
      ∀ parts ∈ gather C (s.admit p) o.subject o.shape.part (o.shape.signers.zip bits)
        (sent.drop ((o.shape.signers.length + 7) / 8)), ∀ m ∈ rebuild C o parts, G.A (.deliver p m)) :
    From G (receive C s now p m) := by
  unfold Spec.receive
  split
  · exact h.deliver (whole ‹_›)
  have h1 := h.admit p
  dsimp only
  split
  · exact h1
  have key : ∀ r : Bool × State, From G r.2 →
      From G (if r.1 then r.2 else r.2.count fun c => { c with malformed := plus c.malformed 1 }) := fun r hr => by
    split
    exacts [hr, hr.count _]
  apply key
  split
  · rename_i e
    have h2 := h1.announced (now := now) (heard _ _ _ e)
    dsimp only
    split
    · rename_i c; exact h2.heed (shown _ _ _ e c.2.1)
    · exact h2
  exacts [h1.asked _ _ _ _, h1.filled (built _ _ ‹_›), h1.failed _ _, h1]
end From

end Refine.ChainRelay.Spec.Src
