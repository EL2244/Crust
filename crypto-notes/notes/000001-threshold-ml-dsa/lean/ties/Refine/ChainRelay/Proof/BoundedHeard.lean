import Refine.ChainRelay.Proof.BoundedHolder
/-! Rule 3 keeps the offers and the lists of announcements in step, and bounded. -/
namespace Refine.ChainRelay.Spec
open List
variable {C : Conf} {s t : State} {now : ℕ}

/-- The wanted slots and the announcements are in order and in step. -/
structure Listed (s : State) : Prop where
  rising : ∀ p, (s.peer p).announced.Pairwise (·.below ·)
  wants : s.wants.Pairwise (·.slot.below ·.slot) ∧ ∀ x ∈ s.wants, x.offers ≠ []
  offers : ∀ p slot, slot ∈ (s.peer p).announced ↔ ∃ x ∈ s.wants, x.slot = slot ∧ ∃ o ∈ x.offers, o.peer = p

theorem split_at {l : List Want} {w : ℕ} {slot : Slot} (h : l.findIdx? (·.slot = slot) = some w) :
    ∃ a x b, l = a ++ x :: b ∧ a.length = w ∧ x.slot = slot := by
  obtain ⟨hw, hp, -⟩ := findIdx?_eq_some_iff_getElem.1 h
  exact ⟨l.take w, l[w], l.drop (w + 1), by simp, by simp; omega, by simpa using hp⟩
theorem alone {a b : List Want} {x : Want} (h : (a ++ x :: b).Pairwise (·.slot.below ·.slot)) :
    ∀ y ∈ a ++ b, y.slot ≠ x.slot := by
  rw [pairwise_append, pairwise_cons] at h
  intro y hy
  rcases mem_append.1 hy with hy | hy
  · exact below_ne (h.2.2 y hy x (by simp))
  · exact (below_ne (h.2.1.1 y hy)).symm
theorem rising_swap {a b : List Want} {x y : Want} (h : (a ++ x :: b).Pairwise (·.slot.below ·.slot))
    (e : y.slot = x.slot) : (a ++ y :: b).Pairwise (·.slot.below ·.slot) := by
  simpa [pairwise_append, e] using h
theorem modify_mid {α : Type} (a b : List α) (x : α) (f : α → α) : (a ++ x :: b).modify a.length f = a ++ f x :: b := by
  induction a with
  | nil => simp
  | cons y a ih => simp [ih]
theorem erase_mid {α : Type} (a b : List α) (x : α) : (a ++ x :: b).eraseIdx a.length = a ++ b := by
  induction a with
  | nil => simp
  | cons y a ih => simp [ih]

/-- A peer's state but for its mark. -/
def unmarked (y : Peer) : Peer := { y with failed := 0 }
theorem marks_parts (k : ℕ) : ∀ (l : List (ℕ × ℕ)) (s : State), ∃ v,
    l.foldl (fun t g => t.mark g.1 k) s = { s with peers := v } ∧ v.map unmarked = s.peers.map unmarked
  | [], s => ⟨s.peers, rfl, rfl⟩
  | g :: l, s => by
    obtain ⟨v, a, b⟩ := marks_parts k l (s.mark g.1 k)
    exact ⟨v, a, b.trans (modify_map_same fun _ _ => rfl)⟩
theorem unmarked_peer (h : t.peers.map unmarked = s.peers.map unmarked) (q : ℕ) :
    unmarked (t.peer q) = unmarked (s.peer q) := by
  have : ∀ u : State, unmarked (u.peer q) = (u.peers.map unmarked).getD q (unmarked {}) := fun u => by
    simp only [State.peer, getD_eq_getElem?_getD, getElem?_map]; cases u.peers[q]? <;> rfl
  rw [this, this, h]

/-- What withdraw leaves: all but the peer's announcement of the slot, and the wanted slots with one changed or gone. -/
theorem withdraw_parts (s : State) (p : ℕ) (x : Slot) : (withdraw s p x).held = s.held ∧ (withdraw s p x).kept = s.kept ∧
    (withdraw s p x).waiting = s.waiting ∧
    (withdraw s p x).peers.map unmarked =
      (s.onPeer p fun y => { y with announced := y.announced.filter (· ≠ x) }).peers.map unmarked ∧
    ((s.wanted x = none ∧ (withdraw s p x).wants = s.wants) ∨ ∃ a y b, s.wants = a ++ y :: b ∧ y.slot = x ∧
      ((y.offers.filter (·.peer ≠ p) = [] ∧ (withdraw s p x).wants = a ++ b) ∨ (y.offers.filter (·.peer ≠ p) ≠ [] ∧
        (withdraw s p x).wants = a ++ { y with offers := y.offers.filter (·.peer ≠ p) } :: b))) := by
  unfold withdraw; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, .inl ⟨‹_›, rfl⟩⟩
  rename_i w e
  obtain ⟨a, y, b, e1, rfl, e2⟩ := split_at e
  have hy : s.want a.length = y := want_eq (by simp [e1])
  rw [hy]
  split
  · obtain ⟨v, e3, e4⟩ := marks_parts (max s.step 1) y.given
      { s.onPeer p fun y => { y with announced := y.announced.filter (· ≠ x) } with wants := s.wants.eraseIdx a.length }
    rw [e3]
    exact ⟨rfl, rfl, rfl, e4, .inr ⟨a, y, b, e1, e2, .inl ⟨‹_›, by dsimp only; rw [e1, erase_mid]⟩⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, .inr ⟨a, y, b, e1, e2, .inr ⟨‹_›, ?_⟩⟩⟩
    show s.wants.modify _ _ = _
    rw [e1, modify_mid]
theorem peer_withdraw (s : State) {p : ℕ} (hp : p < s.peers.length) (x : Slot) (q : ℕ) :
    ((withdraw s p x).peer q).votes = (s.peer q).votes ∧ ((withdraw s p x).peer q).announced =
      if q = p then (s.peer q).announced.filter (· ≠ x) else (s.peer q).announced := by
  have e := unmarked_peer (withdraw_parts s p x).2.2.2.1 q
  rw [peer_changed] at e
  simp only [hp, and_true] at e
  have a := congrArg Peer.votes e
  have b := congrArg Peer.announced e
  by_cases c : q = p
  · rw [if_pos c] at a b ⊢; exact ⟨a, b⟩
  · rw [if_neg c] at a b ⊢; exact ⟨a, b⟩
theorem Listed.withdraw (h : Listed s) {p : ℕ} (hp : p < s.peers.length) (x : Slot) : Listed (withdraw s p x) := by
  have m : ∀ q y, y ∈ ((Spec.withdraw s p x).peer q).announced ↔ y ∈ (s.peer q).announced ∧ ¬(q = p ∧ y = x) := by
    intro q y; rw [(peer_withdraw s hp x q).2]; split <;> simp [*]
  have r : ∀ q, ((Spec.withdraw s p x).peer q).announced.Pairwise (·.below ·) := by
    intro q; rw [(peer_withdraw s hp x q).2]; split
    · exact (h.rising q).sublist filter_sublist
    · exact h.rising q
  have hw := h.wants
  rcases (withdraw_parts s p x).2.2.2.2 with ⟨e0, e⟩ | ⟨a, y, b, e1, rfl, ⟨e2, e⟩ | ⟨e2, e⟩⟩
  · refine ⟨r, e ▸ hw, fun q z => ?_⟩
    rw [m, e, h.offers, and_iff_left_iff_imp]
    rintro ⟨u, hu, rfl, -⟩ ⟨-, e'⟩
    simpa [e'] using findIdx?_eq_none_iff.1 e0 u hu
  · rw [e1] at hw
    refine ⟨r, e ▸ ⟨hw.1.sublist (by simp), fun z hz => hw.2 z (by simp at hz ⊢; tauto)⟩, fun q z => ?_⟩
    rw [m, e, h.offers, e1]
    have all : ∀ o ∈ y.offers, o.peer = p := by simpa using e2
    constructor
    · rintro ⟨⟨u, hu, rfl, o, ho, rfl⟩, hn⟩
      have : u ≠ y := fun e => hn ⟨all o (e ▸ ho), by rw [e]⟩
      exact ⟨u, by simp at hu ⊢; tauto, rfl, o, ho, rfl⟩
    · rintro ⟨u, hu, rfl, ho⟩
      exact ⟨⟨u, by simp at hu ⊢; tauto, rfl, ho⟩, fun e => alone hw.1 u hu e.2⟩
  · rw [e1] at hw
    refine ⟨r, e ▸ ⟨rising_swap hw.1 rfl, fun z hz => ?_⟩, fun q z => ?_⟩
    · simp only [mem_append, mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hw.2 z (by simp [hz])
      · exact e2
      · exact hw.2 z (by simp [hz])
    rw [m, e, h.offers, e1]
    have al := alone hw.1
    simp only [mem_append, mem_cons] at al ⊢
    constructor
    · rintro ⟨⟨u, hu | rfl | hu, rfl, o, ho, rfl⟩, hn⟩
      · exact ⟨u, .inl hu, rfl, o, ho, rfl⟩
      · exact ⟨_, .inr (.inl rfl), rfl, o, mem_filter.2 ⟨ho, by simpa using hn⟩, rfl⟩
      · exact ⟨u, .inr (.inr hu), rfl, o, ho, rfl⟩
    · rintro ⟨u, hu | rfl | hu, rfl, o, ho, rfl⟩
      · exact ⟨⟨u, .inl hu, rfl, o, ho, rfl⟩, fun e => al u (.inl hu) e.2⟩
      · exact ⟨⟨y, .inr (.inl rfl), rfl, o, (mem_filter.1 ho).1, rfl⟩, fun e => by simpa [e.1] using (mem_filter.1 ho).2⟩
      · exact ⟨⟨u, .inr (.inr hu), rfl, o, ho, rfl⟩, fun e => al u (.inr hu) e.2⟩

theorem insert_mid {α : Type} (x : α) : ∀ (l : List α) {i : ℕ}, i ≤ l.length →
    l.insertIdx i x = l.take i ++ x :: l.drop i
  | _, 0, _ => by simp
  | y :: l, i + 1, h => by simp [insert_mid x l (Nat.le_of_succ_le_succ h)]
/-- After join the slot stands at the place that join names. -/
theorem join_parts (h : Listed s) (x : Slot) : ∃ a y b, join s x = (a.length, { s with wants := a ++ y :: b }) ∧
    y.slot = x ∧ (a ++ y :: b).Pairwise (·.slot.below ·.slot) ∧
    (s.wants = a ++ y :: b ∨ (s.wants = a ++ b ∧ y.offers = [])) := by
  unfold join; split
  · obtain ⟨a, y, b, e1, rfl, e2⟩ := split_at ‹_›
    exact ⟨a, y, b, by rw [← e1], e2, e1 ▸ h.wants.1, .inl e1⟩
  · rename_i e
    have hi : s.wants.findIdx (x.below ·.slot) ≤ s.wants.length := findIdx_le_length
    have e1 : insertBy (·.slot.below ·.slot) ({ slot := x } : Want) s.wants =
        s.wants.take (s.wants.findIdx (x.below ·.slot)) ++ { slot := x } :: s.wants.drop (s.wants.findIdx (x.below ·.slot)) :=
      insert_mid _ _ hi
    refine ⟨_, { slot := x }, _, by rw [e1, length_take, min_eq_left hi], rfl, ?_, .inr ⟨by simp, rfl⟩⟩
    rw [← e1]
    exact rising_insertBy Want.slot _ _ h.wants.1 fun y hy => by simpa using findIdx?_eq_none_iff.1 e y hy
theorem hear_parts (x : Want) (o : Offer) (due : ℕ) : (x.hear o due).slot = x.slot ∧
    (∀ q, (∃ u ∈ (x.hear o due).offers, u.peer = q) ↔ q = o.peer ∨ ∃ u ∈ x.offers, u.peer = q) ∧
    ∀ u ∈ (x.hear o due).offers, offerKey u = offerKey o ∨ ∃ v ∈ x.offers, offerKey u = offerKey v := by
  unfold Want.hear
  split
  · rename_i k e
    obtain ⟨y, hy, e⟩ := findIdx?_getElem e
    have e : y.peer = o.peer := of_decide_eq_true e
    refine ⟨rfl, fun q => ?_, fun u hu => ?_⟩
    · have := modify_map_same (l := x.offers) (i := k) (g := (·.peer)) (f := fun old =>
        { (if old.digest = o.digest then old else { o with running := old.running }) with fresh := true })
        fun z hz => by rw [hy] at hz; cases hz; split <;> simp [e]
      simp only [← mem_map (f := Offer.peer), Want.onOffer, this]
      exact ⟨.inr, fun h => h.elim (· ▸ e ▸ mem_map_of_mem (mem_of_getElem? hy)) id⟩
    · rcases of_mem_modify hu with hu | ⟨z, hz, rfl⟩
      · exact .inr ⟨u, hu, rfl⟩
      · split
        · exact .inr ⟨z, mem_of_getElem? hz, rfl⟩
        · exact .inl rfl
  · refine ⟨rfl, fun q => by simp [or_and_right, exists_or, or_comm, eq_comm], fun u hu => ?_⟩
    exact (mem_append.1 hu).elim (fun h => .inr ⟨u, h, rfl⟩) fun h => .inl (by rw [mem_singleton.1 h])
theorem listed_parts (h : Listed s) (o : Offer) (x : Slot) (due : ℕ) : ∃ a y b, y.slot = x ∧
    (a ++ y :: b).Pairwise (·.slot.below ·.slot) ∧ (s.wants = a ++ y :: b ∨ (s.wants = a ++ b ∧ y.offers = [])) ∧
    listed s o x due = State.onPeer { s with wants := a ++ y.hear o due :: b } o.peer
      fun z => { z with announced := addSlot z.announced x } := by
  obtain ⟨a, y, b, e, e1, e2, e3⟩ := join_parts h x
  exact ⟨a, y, b, e1, e2, e3, by simp only [listed, e, State.onWant, modify_mid]⟩
theorem Listed.listed (h : Listed s) {o : Offer} (hp : o.peer < s.peers.length) (x : Slot) (due : ℕ) :
    Listed (listed s o x due) := by
  obtain ⟨a, y, b, rfl, e2, e3, e⟩ := listed_parts h o x due
  obtain ⟨g1, g2, -⟩ := hear_parts y o due
  have m : ∀ q, (Spec.listed s o y.slot due).peer q =
      if q = o.peer then { s.peer q with announced := addSlot (s.peer q).announced y.slot } else s.peer q := by
    intro q; rw [e, peer_changed]; simp only [hp, and_true]; rfl
  have ew : (Spec.listed s o y.slot due).wants = a ++ y.hear o due :: b := by rw [e]; rfl
  have sub : ∀ z, z ∈ a ∨ z ∈ b → z ∈ s.wants := fun z hz => by rcases e3 with e3 | ⟨e3, -⟩ <;> simp [e3] <;> tauto
  refine ⟨fun q => ?_, ew ▸ ⟨rising_swap e2 g1, fun z hz => ?_⟩, fun q z => ?_⟩
  · rw [m]; split
    · exact rising_addSlot (h.rising q) _
    · exact h.rising q
  · simp only [mem_append, mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact h.wants.2 z (sub z (.inl hz))
    · obtain ⟨u, hu, -⟩ := (g2 o.peer).2 (.inl rfl)
      exact ne_nil_of_mem hu
    · exact h.wants.2 z (sub z (.inr hz))
  have m' : z ∈ ((Spec.listed s o y.slot due).peer q).announced ↔ (q = o.peer ∧ z = y.slot) ∨ z ∈ (s.peer q).announced := by
    rw [m]; split <;> simp [mem_addSlot, *]
  rw [m', ew, h.offers]
  simp only [mem_append, mem_cons]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨u, hu, rfl, ho⟩)
    · exact ⟨_, .inr (.inl rfl), g1, (g2 _).2 (.inl rfl)⟩
    · have : u ∈ a ∨ u = y ∨ u ∈ b := by rcases e3 with e3 | ⟨e3, -⟩ <;> simp [e3] at hu <;> tauto
      rcases this with hu | rfl | hu
      · exact ⟨u, .inl hu, rfl, ho⟩
      · exact ⟨_, .inr (.inl rfl), g1, (g2 _).2 (.inr ho)⟩
      · exact ⟨u, .inr (.inr hu), rfl, ho⟩
  · rintro ⟨u, hu | rfl | hu, rfl, ho⟩
    · exact .inr ⟨u, sub u (.inl hu), rfl, ho⟩
    · rcases (g2 q).1 ho with e' | ho
      · exact .inl ⟨e', g1⟩
      · rcases e3 with e3 | ⟨-, e3⟩
        · exact .inr ⟨y, by simp [e3], g1.symm, ho⟩
        · simp [e3] at ho
    · exact .inr ⟨u, sub u (.inr hu), rfl, ho⟩

/-- Withdrawing a list of slots takes just these out of the peer's announcements. -/
theorem withdraw_all {p : ℕ} : ∀ (l : List Slot) (s : State), Listed s → p < s.peers.length →
    let t := l.foldl (withdraw · p) s
    Listed t ∧ t.held = s.held ∧ t.kept = s.kept ∧ t.waiting = s.waiting ∧ t.peers.length = s.peers.length ∧
    (∀ x ∈ t.wants, ∀ o ∈ x.offers, ∃ y ∈ s.wants, o ∈ y.offers) ∧ ∀ q, (t.peer q).votes = (s.peer q).votes ∧
      (t.peer q).announced = if q = p then (s.peer q).announced.filter (· ∉ l) else (s.peer q).announced
  | [], s, h, _ => ⟨h, rfl, rfl, rfl, rfl, fun x hx _ ho => ⟨x, hx, ho⟩, fun q => by simp⟩
  | x :: l, s, h, hp => by
    obtain ⟨a, b, c, d, e⟩ := withdraw_parts s p x
    have hl : (withdraw s p x).peers.length = s.peers.length := by simpa [State.onPeer] using congrArg length d
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := withdraw_all l (withdraw s p x) (h.withdraw hp x) (hl ▸ hp)
    refine ⟨g1, g2.trans a, g3.trans b, g4.trans c, g5.trans hl, fun z hz o ho => ?_, fun q => ?_⟩
    · obtain ⟨y, hy, ho⟩ := g6 z hz o ho
      rcases e with ⟨-, e⟩ | ⟨a, u, b, e1, -, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e] at hy
      · exact ⟨y, hy, ho⟩
      · exact ⟨y, by simp [e1] at hy ⊢; tauto, ho⟩
      · simp only [mem_append, mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact ⟨y, by simp [e1, hy], ho⟩
        · exact ⟨u, by simp [e1], mem_of_mem_filter ho⟩
        · exact ⟨y, by simp [e1, hy], ho⟩
    · refine ⟨(g7 q).1.trans (peer_withdraw s hp x q).1, (g7 q).2.trans ?_⟩
      rw [(peer_withdraw s hp x q).2]
      split
      · simp [filter_filter, Bool.and_comm]
      · rfl
/-- The highest announcements stay, and as many of the lower ones at most. -/
theorem trimmed_le {l : List Slot} (h : l.Pairwise (·.below ·)) (n : ℕ) (q : Slot → Bool) :
    (l.filter (· ∉ (l.take (l.length - n)).filter (!q ·) ++
      ((l.take (l.length - n)).filter q).take (((l.take (l.length - n)).filter q).length - n))).length ≤ 2 * n := by
  generalize hl : l.take (l.length - n) = low
  generalize ha : low.filter q = asked
  have nd : l.Nodup := h.imp below_ne
  have := (subperm_of_subset (nd.filter (· ∉ low.filter (!q ·) ++ asked.take (asked.length - n)))
    (l₂ := l.drop (l.length - n) ++ asked.drop (asked.length - n)) fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      simp only [mem_append, mem_filter, not_or, decide_eq_true_eq] at h2 ⊢
      rw [← take_append_drop (l.length - n) l, hl, mem_append] at h1
      refine h1.symm.imp_right fun h1 => ?_
      have : y ∈ asked := ha ▸ mem_filter.2 ⟨h1, by simpa [h1] using h2.1⟩
      rw [← take_append_drop (asked.length - n) asked, mem_append] at this
      exact this.resolve_left h2.2).length_le
  simp only [length_append, length_drop] at this
  omega
theorem Bounded.listed (h : Bounded C s) : Listed s := ⟨fun p => (h.announced p).2, h.wants, h.offers⟩
theorem Bounded.heard (ok : Ok C s) (h : Bounded C s) {o : Offer} (hp : o.peer < C.n) (x : Slot) (due : ℕ) :
    Bounded C (trim C (Spec.listed s o x due) o.peer) := by
  have hl : o.peer < s.peers.length := hp.trans_le ok.peers.1
  have g := h.listed.listed hl x due
  obtain ⟨a, y, b, -, -, -, e⟩ := listed_parts h.listed o x due
  have m : ∀ q, (Spec.listed s o x due).peer q =
      if q = o.peer then { s.peer q with announced := addSlot (s.peer q).announced x } else s.peer q := by
    intro q; rw [e, peer_changed]; simp only [hl, and_true]; rfl
  obtain ⟨g1, g2, g3, g4, -, -, g7⟩ := withdraw_all (p := o.peer) _ (Spec.listed s o x due) g (by simpa [e, State.onPeer])
  unfold trim
  refine ⟨?_, ?_, fun q => ?_, fun q => ⟨?_, g1.rising q⟩, ?_, g1.wants, g1.offers⟩
  · rw [g3, e]; exact h.kept
  · rw [g2, e]; exact h.held
  · rw [(g7 q).1, m]; split <;> exact h.votes q
  · rw [(g7 q).2]; split
    · rename_i e'; subst e'
      rw [if_pos hp]; exact trimmed_le (g.rising _) _ _
    · rw [m, if_neg ‹_›]; exact (h.announced q).1
  · rw [g4, e]; exact h.waiting

end Refine.ChainRelay.Spec
