import Refine.ChainRelay.Proof.Ok
/-! Most steps add nothing to the store. -/
namespace Refine.ChainRelay.Spec
open List
variable {C : Conf} {s t : State} {now c : ℕ}

def keptKey (k : Kept) : Slot × Bytes × ℕ := (k.slot, k.digest, k.held)
def offerKey (o : Offer) : ℕ × Bytes × Bytes := (o.peer, o.subject, o.frame)
def wantKey (x : Want) : Slot × List (ℕ × Bytes × Bytes) := (x.slot, x.offers.map offerKey)
/-- y holds some of the votes of x, and the same announcements. -/
def Peer.Within (y x : Peer) : Prop :=
  y.votes.map (·.message) <+ x.votes.map (·.message) ∧ y.announced = x.announced
theorem Peer.Within.refl (x : Peer) : x.Within x := ⟨Sublist.refl _, rfl⟩

/-- t stores no more than s, and numbers its peers below c if s does. -/
structure Shrinks (c : ℕ) (s t : State) : Prop where
  held : t.held = s.held
  kept : t.kept.map keptKey <+ s.kept.map keptKey
  waiting : t.waiting.map (·.peer) <+ s.waiting.map (·.peer)
  peers : ∀ p, (t.peer p).Within (s.peer p)
  wants : t.wants.map wantKey = s.wants.map wantKey
  len : s.peers.length ≤ c → t.peers.length ≤ c

namespace Shrinks
theorem refl (c : ℕ) (s : State) : Shrinks c s s :=
  ⟨rfl, Sublist.refl _, Sublist.refl _, fun _ => .refl _, rfl, id⟩
theorem trans {u : State} (h : Shrinks c s t) (g : Shrinks c t u) : Shrinks c s u :=
  ⟨g.held.trans h.held, g.kept.trans h.kept, g.waiting.trans h.waiting,
    fun p => ⟨(g.peers p).1.trans (h.peers p).1, (g.peers p).2.trans (h.peers p).2⟩, g.wants.trans h.wants,
    fun a => g.len (h.len a)⟩
/-- A step that leaves peers, wanted slots and held slots alone. -/
theorem of {u : State} (h : Shrinks c s t) (a : u.held = t.held) (b : u.kept.map keptKey <+ t.kept.map keptKey)
    (d : u.waiting <+ t.waiting) (e : u.peers = t.peers) (g : u.wants.map wantKey = t.wants.map wantKey) :
    Shrinks c s u :=
  h.trans ⟨a, b, d.map _, fun p => by unfold State.peer; rw [e]; exact .refl _, g, fun x => e ▸ x⟩
theorem same {u : State} (h : Shrinks c s t) (a : u.held = t.held := by rfl) (b : u.kept = t.kept := by rfl)
    (d : u.waiting = t.waiting := by rfl) (e : u.peers = t.peers := by rfl) (g : u.wants = t.wants := by rfl) :
    Shrinks c s u := h.of a (by rw [b]) (by rw [d]) e (by rw [g])
theorem withPeers (h : Shrinks c s t) {l : List Peer} (hl : l.length = t.peers.length)
    (hv : ∀ q (a : q < l.length) (b : q < t.peers.length), l[q].Within t.peers[q]) :
    Shrinks c s { t with peers := l } := by
  refine h.trans ⟨rfl, Sublist.refl _, Sublist.refl _, fun q => ?_, rfl, fun a => hl ▸ a⟩
  by_cases hq : q < l.length
  · simpa [State.peer, getD_eq_getElem?_getD, hq, hl ▸ hq] using hv q hq (hl ▸ hq)
  · simpa [State.peer, getD_eq_getElem?_getD, hq, hl ▸ hq] using Peer.Within.refl _
theorem onPeer (h : Shrinks c s t) (p : ℕ) {f : Peer → Peer} (hf : ∀ y, (f y).Within y) :
    Shrinks c s (t.onPeer p f) := by
  refine h.withPeers (by simp) fun q a b => ?_
  rw [getElem_modify]; split
  · exact hf _
  · exact .refl _
theorem onVote (h : Shrinks c s t) (p k : ℕ) {f : Vote → Vote} (hf : ∀ v, (f v).message = v.message) :
    Shrinks c s (t.onPeer p (·.onVote k f)) :=
  h.onPeer p fun y => ⟨by
    show (y.votes.modify k f).map _ <+ _
    rw [modify_map_same fun v _ => hf v], rfl⟩
theorem onWant (h : Shrinks c s t) (w : ℕ) {f : Want → Want} (hf : ∀ x, wantKey (f x) = wantKey x) :
    Shrinks c s (t.onWant w f) :=
  h.of rfl (Sublist.refl _) (Sublist.refl _) rfl (modify_map_same fun x _ => hf x)
theorem emit (h : Shrinks c s t) (a : Action) : Shrinks c s (t.emit a) := h.same
theorem count (h : Shrinks c s t) (f : Counts → Counts) : Shrinks c s (t.count f) := h.same
theorem stepped (h : Shrinks c s t) : Shrinks c s t.stepped := h.same
theorem mark (h : Shrinks c s t) (p k : ℕ) : Shrinks c s (t.mark p k) := h.onPeer p fun y => .refl y
theorem refuse (h : Shrinks c s t) (p : ℕ) (d : Bytes) : Shrinks c s (refuse t p d) := h.same
theorem drained (h : Shrinks c s t) : Shrinks c s (drained C t now) := ite_keeps h h.same
theorem admit (h : Shrinks c s t) {p : ℕ} (hp : p < c) : Shrinks c s (t.admit p) := by
  refine h.trans ⟨rfl, Sublist.refl _, Sublist.refl _, fun q => ?_, rfl, fun a => ?_⟩
  · have : (t.admit p).peer q = t.peer q := by
      simp only [State.peer, State.admit, getD_eq_getElem?_getD, getElem?_append, getElem?_replicate]
      split
      · rfl
      · rw [getElem?_eq_none (by omega)]; split <;> rfl
    rw [this]; exact .refl _
  · simp only [State.admit, length_append, length_replicate]; omega
theorem reach (h : Shrinks c s t) (v : ℕ) : Shrinks c s (reach C t now v) := ite_keeps h (ite_keeps h.same h.same)
theorem replay (h : Shrinks c s t) : Shrinks c s (replay t) := by
  refine (h.withPeers (l := (Spec.replay t).peers) (by simp [Spec.replay]) fun q a b => ?_).same
  simp only [Spec.replay, getElem_map]
  split
  · exact .refl _
  · refine ⟨?_, rfl⟩
    rw [map_map, map_congr_left (g := (·.message)) fun v _ => by simp only [Function.comp]; split <;> rfl]
theorem unplayed (h : Shrinks c s t) (p : ℕ) (m : Bytes) : Shrinks c s (unplayed t now p m) := by
  unfold Spec.unplayed; split
  · exact h
  · exact (h.onVote p _ (f := fun v => { v with early := true }) fun _ => rfl).same
theorem thank (h : Shrinks c s t) (x : Slot) (m : Bytes) : Shrinks c s (thank C t x m) := by
  unfold Spec.thank; split
  · exact h.mark _ _
  · exact h
theorem expire (h : Shrinks c s t) : Shrinks c s (expire C t now) :=
  h.of rfl ((unexpired_suffix ..).sublist.map _) (Sublist.refl _) rfl rfl
theorem eraseAsk (h : Shrinks c s t) (i : ℕ) : Shrinks c s { t with waiting := t.waiting.eraseIdx i } :=
  h.of rfl (Sublist.refl _) (eraseIdx_sublist ..) rfl rfl
theorem filterAsks (h : Shrinks c s t) (q : Waiting → Bool) : Shrinks c s { t with waiting := t.waiting.filter q } :=
  h.of rfl (Sublist.refl _) filter_sublist rfl rfl
theorem turnAway (h : Shrinks c s t) (i : ℕ) : Shrinks c s (turnAway C t now i) := (h.eraseAsk i).drained.refuse _ _
theorem answer (h : Shrinks c s t) (i : ℕ) : Shrinks c s (answer C t now i) := by
  have h1 : ∀ k, Shrinks c s (Spec.drained C (if (t.ask i).peer < C.n
      then { t with waiting := t.waiting.eraseIdx i, cycle := k }
      else { t with waiting := t.waiting.eraseIdx i, outer := k }) now) := fun k =>
    Shrinks.drained (ite_keeps (h.eraseAsk i).same (h.eraseAsk i).same)
  have h2 : ∀ {u : State}, Shrinks c s u → ∀ k p n, Shrinks c s (charge C u k p n) := fun hu k p n =>
    hu.onPeer p fun y => .refl y
  unfold Spec.answer
  dsimp only
  split
  · exact (h1 _).refuse _ _
  split
  · exact ((h2 (h1 (cycleOf C t (t.ask i).peer)) ‹Kept› (t.ask i).peer ((t.ask i).missing.count true)).onPeer
      (t.ask i).peer (f := fun y => { y with cycle := plus (cycleOf C t (t.ask i).peer) 1 }) fun y => .refl y).same
  · exact (h2 (h1 _) _ _ _).refuse _ _
theorem serve (h : Shrinks c s t) : Shrinks c s (serve C t now) :=
  iterate_keeps (P := Shrinks c s) (fun u hu => by
    unfold serveOne; split
    · exact hu.answer _
    · exact hu) _ _ h
theorem deliver (h : Shrinks c s t) {p : ℕ} (hp : p < c) (m : Bytes) : Shrinks c s (deliver C t now p m) := by
  have h1 := h.admit hp
  unfold Spec.deliver
  refine Shrinks.emit ?_ _
  split
  · exact h1
  split
  · exact h1.mark _ _
  · exact h1.onWant _ fun _ => rfl
theorem block (h : Shrinks c s t) {p : ℕ} (hp : p < c) (b : Bool) : Shrinks c s (block C t now p b) := by
  have h1 := (h.admit hp).onPeer p (f := fun x => { x with blocked := b }) fun y => .refl y
  unfold Spec.block; dsimp only
  split
  · exact h1
  have h3 := ((h1.onPeer p (f := fun x => { x with votes := x.votes.filter (now < ·.pinned) })
    fun _ => ⟨filter_sublist.map _, rfl⟩).filterAsks (·.peer ≠ p)).drained (C := C) (now := now)
  refine h3.of rfl (Sublist.refl _) (Sublist.refl _) rfl ?_
  dsimp only
  rw [map_map]
  exact map_congr_left fun x _ => by simp only [Function.comp, Want.blocked]; split <;> rfl
end Shrinks
theorem key_onOffer (x : Want) (k : ℕ) {f : Offer → Offer} (hf : ∀ o, offerKey (f o) = offerKey o) :
    wantKey (x.onOffer k f) = wantKey x := by
  show (x.slot, (x.offers.modify k f).map offerKey) = _
  rw [modify_map_same fun o _ => hf o]; rfl

end Refine.ChainRelay.Spec
