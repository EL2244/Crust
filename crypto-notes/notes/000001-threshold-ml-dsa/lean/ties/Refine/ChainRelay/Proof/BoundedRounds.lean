import Refine.ChainRelay.Proof.BoundedShrinks
/-! Answers, rounds and ticks add nothing to the store. -/
namespace Refine.ChainRelay.Spec
open List
variable {C : Conf} {s t : State} {now c : ℕ}

namespace Shrinks
theorem failed (h : Shrinks c s t) (p : ℕ) (d : Bytes) : Shrinks c s (failed t now p d) := by
  unfold Spec.failed
  split
  · exact h
  rename_i w k _
  have h1 := h.onWant w (f := (·.onOffer k fun o => { o with opened := none, running := false }))
    fun x => key_onOffer x k fun _ => rfl
  dsimp only
  split
  · exact h1
  split
  · exact (h1.mark _ _).onWant w fun _ => rfl
  · exact h1.mark _ _
theorem filled (h : Shrinks c s t) {p : ℕ} (hp : p < c) (d sent : Bytes) : Shrinks c s (filled C t now p d sent).2 := by
  unfold Spec.filled
  split
  · exact h
  rename_i w k _
  dsimp only
  split
  · exact h.failed _ _
  split
  · exact h.failed _ _
  split
  · exact h.failed _ _
  · rename_i m _
    have h1 := h.onWant w
      (f := (·.onOffer k fun y => { y with opened := none, running := false, answer := some (C.hash m) }))
      fun x => key_onOffer x k fun _ => rfl
    dsimp only
    exact (h1.count _).deliver hp m
theorem onKept (h : Shrinks c s t) (k : ℕ) {f : Kept → Kept} (hf : ∀ y, keptKey (f y) = keptKey y) :
    Shrinks c s { t with kept := t.kept.modify k f } :=
  h.of rfl (by dsimp only; rw [modify_map_same fun y _ => hf y]) (Sublist.refl _) rfl rfl
theorem noted (h : Shrinks c s t) (p : ℕ) (x : Slot) : Shrinks c s (noted C t now p x) := by
  have k := ((h.onPeer p (f := fun y => { y with since := plus y.since 1 }) fun y => .refl y).filterAsks
    fun w => w.peer ≠ p ∨ ¬x.covers w.slot).drained (C := C) (now := now)
  unfold Spec.noted; dsimp only
  split
  · exact k.onKept _ fun _ => rfl
  · exact k
theorem close (h : Shrinks c s t) (w : ℕ) : Shrinks c s (close C t now w) :=
  Shrinks.onWant (foldl_keeps (P := Shrinks c s) (fun _ _ _ hu => hu.mark _ _) _ h) w fun x => by split <;> rfl
theorem park (h : Shrinks c s t) (w : ℕ) : Shrinks c s (park C t now w).2 := by
  unfold Spec.park
  split
  · exact h
  dsimp only
  generalize (if (t.want w).given = [] then (t.want w).reach else 0) = handed
  split
  · exact h
  refine Shrinks.onWant (Shrinks.close ?_ w) w fun _ => rfl
  split
  · exact h.onWant _ fun _ => rfl
  · exact h
theorem markLate (h : Shrinks c s t) : Shrinks c s (markLate C t now) := by
  refine (h.withPeers (l := (Spec.markLate C t now).peers) (by simp [Spec.markLate]) fun q a b => ?_).of rfl
    (Sublist.refl _) (Sublist.refl _) rfl ?_
  · simp only [Spec.markLate, getElem_mapIdx]; split <;> exact .refl _
  · simp only [Spec.markLate, map_map]
    refine map_congr_left fun x _ => ?_
    simp only [Function.comp, wantKey, map_map]
    congr 1
    exact map_congr_left fun o _ => by simp only [Function.comp]; split <;> rfl
theorem pin (h : Shrinks c s t) (subject : Bytes) (j : ℕ) : Shrinks c s (pin C t now subject j) := by
  unfold Spec.pin
  split
  · exact ite_keeps (h.onVote j _ (f := fun v => { v with pinned := after now C.keep }) fun _ => rfl) h
  · exact h
theorem claim (subject salt : Bytes) : ∀ (l : List ℕ) {t : State}, Shrinks c s t →
    Shrinks c s (claim C now subject salt l t).2.2
  | [], _, h => h
  | j :: l, _, h => Shrinks.claim subject salt l (h.pin subject j)
theorem round {key} (salt : Bytes) (width : ℕ) : ∀ (l : List ℕ) (count gap most : ℕ) (r : State × Want),
    Shrinks c s r.1 ∧ wantKey r.2 = key → Shrinks c s (round C now salt width l count gap most r).1 ∧
      wantKey (round C now salt width l count gap most r).2 = key
  | [], _, _, _, _, h => h
  | k :: l, _, _, _, (t, x), h => by
    unfold Spec.round; dsimp only
    split
    · exact h
    · refine Shrinks.round salt width l _ _ _ _
        ⟨(((Shrinks.claim _ salt _ h.1).emit _).count _).onPeer _ fun y => .refl y, ?_⟩
      exact (key_onOffer x k (f := fun y => { y with fresh := false, opened := some now, running := true })
        fun _ => rfl).trans h.2
/-- The slot that was out for its round comes back. -/
theorem back {u : State} {w : ℕ} {a x : Want} (h : Shrinks c s t) (g : Shrinks c { t with wants := t.wants.set w a } u)
    (e : wantKey x = wantKey (t.want w)) : Shrinks c s { u with wants := u.wants.set w x } := by
  refine h.trans ⟨g.held, g.kept, g.waiting, g.peers, ?_, g.len⟩
  dsimp only
  rw [map_set, g.wants, e]; dsimp only
  rw [map_set, set_set, ← map_set]
  congr 1
  by_cases hw : w < t.wants.length
  · simp [State.want, getD_eq_getElem?_getD, hw]
  · exact set_eq_of_length_le (by omega)
theorem pursue (f : C.Fits) (hc : C.n ≤ c) (ok : Ok C t) (h : Shrinks c s t) (w : ℕ) :
    Shrinks c s (pursue C t now w) := by
  have h1 := (h.close (C := C) (now := now) w).stepped
  have o1 := (ok.close (now := now) w).stepped
  obtain ⟨again, r, hr, e⟩ := pursue_cases C t now w
  have o3 : Ok C r.1 ∧ r.2.Ok C := hr ▸ foldl_keeps (P := fun r : State × Want => Ok C r.1 ∧ r.2.Ok C)
    (fun _ a _ ht => Ok.giveAgain ht a) _ ⟨o1.setWant w (Want.ok_new _), o1.want w⟩
  have h3 : Shrinks c (opening C t now w).1 r.1 ∧ wantKey r.2 = wantKey ((Spec.close C t now w).stepped.want w) :=
    hr ▸ foldl_keeps (P := fun r : State × Want => Shrinks c (opening C t now w).1 r.1 ∧
      wantKey r.2 = wantKey ((Spec.close C t now w).stepped.want w))
      (fun r a _ ht => ⟨((ht.1.mark _ _).count _).emit _,
        (key_onOffer r.2 a.1 (f := fun o => { o with fresh := false }) fun _ => rfl).trans ht.2⟩) _ ⟨.refl _ _, rfl⟩
  rcases e with ⟨k, m, e⟩ | ⟨salt, width, order, z, hz, e⟩ <;> rw [e]
  · exact ((h1.back h3.1 ((key_onOffer r.2 k (f := fun o => { o with fresh := false }) fun _ => rfl).trans h3.2)).count
      _).deliver ((o3.2.offer_lt f k).trans_le hc) m
  · have hk : wantKey z = wantKey r.2 := by
      rcases hz with rfl | rfl
      · rfl
      · unfold Want.rest; split <;> rfl
    have h4 := Shrinks.round (C := C) (now := now) salt width order 0 0 0 (r.1, z) ⟨h3.1, hk.trans h3.2⟩
    exact h1.back h4.1 h4.2
theorem askInTurn (h : Shrinks c s t) (last : Bool) (w k : ℕ) : Shrinks c s (askInTurn C t now last w k) := by
  have h4 := Shrinks.round (C := C) (now := now) (c := c) (draw C t.stepped).1 1 [k] 0 0 0
    ({ t.stepped with wants := t.stepped.wants.set w { slot := (t.stepped.want w).slot } }, t.stepped.want w) ⟨.refl _ _, rfl⟩
  rw [askInTurn_eq]
  refine Shrinks.onPeer ?_ _ fun y => .refl y
  exact h.stepped.back h4.1 h4.2
theorem takeTurn (h : Shrinks c s t) : Shrinks c s (takeTurn C t now) :=
  takeTurn_keeps h (fun _ last w k ht _ _ _ => ht.askInTurn last w k) fun _ _ _ ht => ht.same
theorem heardOf (h : Shrinks c s t) (p : ℕ) : Shrinks c s (heardOf C t now p) :=
  ite_keeps (h.onPeer p fun y => .refl y) h
theorem heed (h : Shrinks c s t) (p : ℕ) : Shrinks c s (heed C t now p) := by
  unfold Spec.heed
  dsimp only
  split
  · exact (Shrinks.onPeer (t := { t with turn := _ }) h.same p (f := fun y => { y with heard := after now C.timeout })
      fun y => .refl y).emit _
  · exact h.same
theorem tick (f : C.Fits) (hc : C.n ≤ c) (ok : Ok C s) : Shrinks c s (tick C s now) :=
  (search_keeps (P := fun t => Ok C t ∧ Shrinks c s t) ⟨ok, .refl _ _⟩ (fun _ h => ⟨h.1.markLate, h.2.markLate⟩)
    (fun _ w h => ⟨h.1.park w, h.2.park w⟩) (fun _ w h => ⟨h.1.pursue f w, h.2.pursue f hc h.1 w⟩)
    (fun _ h => ⟨h.1.takeTurn, h.2.takeTurn⟩) (fun _ h => ⟨h.1.replay, h.2.replay⟩) fun _ h => ⟨h.1.expire, h.2.expire⟩).2.serve
end Shrinks

/-- The claim on offers, read on the keys. -/
theorem offers_iff (l : List Want) (p : ℕ) (slot : Slot) : (∃ x ∈ l, x.slot = slot ∧ ∃ o ∈ x.offers, o.peer = p) ↔
    ∃ y ∈ l.map wantKey, y.1 = slot ∧ p ∈ y.2.map (·.1) := by
  simp [wantKey, offerKey]
theorem Bounded.shrinks (h : Bounded C s) (g : Shrinks c s t) : Bounded C t := by
  have k1 : t.kept.map (·.slot) <+ s.kept.map (·.slot) := by simpa [keptKey, Function.comp_def] using g.kept.map (·.1)
  have k2 : t.kept.map (·.digest) <+ s.kept.map (·.digest) := by
    simpa [keptKey, Function.comp_def] using g.kept.map (·.2.1)
  refine ⟨⟨(by simpa using g.kept.length_le : _ ≤ s.kept.length).trans h.kept.1, h.kept.2.1.sublist k1,
    h.kept.2.2.sublist k2⟩, g.held ▸ h.held,
    fun p => (by simpa using (g.peers p).1.length_le : _ ≤ (s.peer p).votes.length).trans (h.votes p),
    fun p => (g.peers p).2 ▸ h.announced p, fun p => ?_, ⟨?_, fun x hx => ?_⟩, fun p slot => ?_⟩
  · have := g.waiting.countP_le (p := (· = p))
    simp only [countP_map] at this
    exact this.trans (h.waiting p)
  · exact (pairwise_map (f := wantKey) (R := fun a b => a.1.below b.1 = true)).1
      (g.wants ▸ pairwise_map.2 h.wants.1)
  · obtain ⟨y, hy, e⟩ := mem_map.1 (g.wants ▸ mem_map_of_mem (f := wantKey) hx)
    intro e'
    have := h.wants.2 y hy
    simp [wantKey, e'] at e
    exact this e.2
  · rw [(g.peers p).2, h.offers, offers_iff, offers_iff, g.wants]

end Refine.ChainRelay.Spec
