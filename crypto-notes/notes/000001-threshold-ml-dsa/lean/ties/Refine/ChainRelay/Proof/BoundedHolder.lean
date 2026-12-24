import Refine.ChainRelay.Proof.BoundedRounds
/-! The steps of the holder that add to the store. -/
namespace Refine.ChainRelay.Spec
open List
variable {C : Conf} {s t : State} {now : ℕ}

theorem below_trans {a b c : Slot} (h : a.below b) (g : b.below c) : a.below c := by
  simp only [Slot.below, decide_eq_true_eq] at *; omega
theorem below_ne {a b : Slot} (h : a.below b) : a ≠ b := by
  rintro rfl; simp [Slot.below] at h
theorem below_total {a b : Slot} (h : a ≠ b) (g : ¬a.below b) : b.below a := by
  obtain ⟨v, k⟩ := a; obtain ⟨w, j⟩ := b
  simp only [Slot.below, decide_eq_true_eq, ne_eq, Slot.mk.injEq] at *
  cases k <;> cases j <;> simp [Kind.rank] at * <;> omega
theorem insertBy_cons {α : Type} (b : α → α → Bool) (x y : α) (l : List α) :
    insertBy b x (y :: l) = if b x y then x :: y :: l else y :: insertBy b x l := by
  unfold insertBy; rw [findIdx_cons]; cases b x y <;> simp
theorem rising_insertBy {α : Type} (g : α → Slot) (x : α) : ∀ l : List α, l.Pairwise (fun a b => (g a).below (g b)) →
    (∀ y ∈ l, g y ≠ g x) → (insertBy (fun a b => (g a).below (g b)) x l).Pairwise fun a b => (g a).below (g b)
  | [], _, _ => by simp [insertBy]
  | y :: l, h, hx => by
    rw [insertBy_cons]
    obtain ⟨h1, h2⟩ := pairwise_cons.1 h
    split
    · rename_i b
      exact pairwise_cons.2 ⟨fun z hz => (mem_cons.1 hz).elim (· ▸ b) fun hz => below_trans b (h1 z hz), h⟩
    · rename_i b
      refine pairwise_cons.2 ⟨fun z hz => ?_, rising_insertBy g x l h2 fun z hz => hx z (by simp [hz])⟩
      exact (mem_insertBy.1 hz).elim (· ▸ below_total (hx y (by simp)).symm b) (h1 z)
theorem rising_addSlot {l : List Slot} (h : l.Pairwise (·.below ·)) (x : Slot) : (addSlot l x).Pairwise (·.below ·) := by
  unfold addSlot; split
  · exact h
  · exact rising_insertBy id x l h fun y hy e => ‹x ∉ l› ((show y = x from e) ▸ hy)
theorem mem_addSlot {l : List Slot} {x y : Slot} : y ∈ addSlot l x ↔ y = x ∨ y ∈ l := by
  unfold addSlot; split
  · exact ⟨.inr, fun h => h.elim (· ▸ ‹x ∈ l›) id⟩
  · exact mem_insertBy
theorem length_addSlot (l : List Slot) (x : Slot) : (addSlot l x).length ≤ l.length + 1 := by
  unfold addSlot insertBy; split
  · omega
  · rw [length_insertIdx]; split <;> omega
theorem peer_changed (s : State) (p q : ℕ) (f : Peer → Peer) :
    (s.onPeer p f).peer q = if q = p ∧ p < s.peers.length then f (s.peer q) else s.peer q := by
  simp only [State.peer, State.onPeer, getD_eq_getElem?_getD, getElem?_modify]
  by_cases e : q = p
  · subst e
    by_cases h : q < s.peers.length <;> simp [h]
  · simp [e, Ne.symm e]
theorem peer_markHeld (s : State) (x : Slot) (p : ℕ) : (markHeld s x).peer p = (s.peer p).forget x := by
  obtain ⟨_, _, e⟩ := markHeld_eq s x
  simp only [e, State.peer, getD_eq_getElem?_getD, getElem?_map]
  cases s.peers[p]? <;> rfl

theorem Bounded.markHeld (h : Bounded C s) (x : Slot) : Bounded C (markHeld s x) := by
  have hh : (Spec.markHeld s x).held.length ≤ 1024 ∧ (Spec.markHeld s x).held.Pairwise (·.below ·) := by
    have a := length_addSlot s.held x
    have b := rising_addSlot h.held.2 x
    have c := h.held.1
    unfold Spec.markHeld; dsimp only
    split_ifs
    · exact ⟨(length_filter_le ..).trans c, h.held.2.sublist filter_sublist⟩
    · exact h.held
    · exact ⟨by simp only [length_tail]; omega, b.sublist (tail_sublist _)⟩
    · exact ⟨by dsimp only; omega, b⟩
  obtain ⟨_, _, e⟩ := markHeld_eq s x
  have ew : (Spec.markHeld s x).wants = s.wants.filter (!x.covers ·.slot) := by rw [e]
  refine ⟨e ▸ h.kept, hh, fun p => ?_, fun p => ?_, e ▸ h.waiting, ?_, fun p y => ?_⟩
  · rw [peer_markHeld]; exact (length_filter_le ..).trans (h.votes p)
  · rw [peer_markHeld]
    exact ⟨(length_filter_le ..).trans (h.announced p).1, (h.announced p).2.sublist filter_sublist⟩
  · rw [ew]; exact ⟨h.wants.1.sublist filter_sublist, fun z hz => h.wants.2 z (mem_of_mem_filter hz)⟩
  · rw [peer_markHeld, ew]
    simp only [Peer.forget, mem_filter, h.offers]
    exact ⟨fun ⟨⟨z, a, b, c⟩, d⟩ => ⟨z, ⟨a, b ▸ d⟩, b, c⟩, fun ⟨z, ⟨a, d⟩, b, c⟩ => ⟨⟨z, a, b, c⟩, b ▸ d⟩⟩
theorem unexpired_le (C : Conf) (now : ℕ) : ∀ l, (unexpired C now l).length ≤ C.keepMost
  | [] => Nat.zero_le _
  | k :: l => by
    unfold unexpired; split
    · exact unexpired_le C now l
    · simp only [length_cons]; omega
theorem nodup_moved {α β : Type} {l : List α} {i : ℕ} {x y : α} (g : α → β) (h : (l.map g).Nodup) (hx : l[i]? = some x)
    (e : g y = g x) : ((l.eraseIdx i ++ [y]).map g).Nodup := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have : (l.eraseIdx i ++ [y]).map g ~ l.map g := by
    rw [map_append, map_singleton, e]
    exact perm_append_comm.trans ((getElem_cons_eraseIdx_perm hi).map g)
  exact this.nodup_iff.2 h
theorem nodup_fresh {α β : Type} {l : List α} {q : α → Bool} {x y : α} (g : α → β) (h : (l.map g).Nodup)
    (hq : ∀ z, q z → g z ≠ g x) (e : g y = g x) : ((l.filter q ++ [y]).map g).Nodup := by
  rw [map_append, map_singleton, e]
  refine nodup_append.2 ⟨h.sublist (filter_sublist.map g), by simp, fun a ha b hb => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_map.1 ha
  rw [mem_singleton.1 hb]; exact hq z (mem_filter.1 hz).2
/-- The state in which a certificate is looked up in the store. -/
def entered (C : Conf) (s : State) (now : ℕ) (x : Slot) (m : Bytes) : State :=
  if x.kind = .notarize then markHeld (thank C s x m) x else reach C (markHeld (thank C s x m) x) now x.view
theorem broadcast_grows (C : Conf) (s : State) (now : ℕ) (m : Bytes) : (broadcast C s now m).2 = s ∨
    ∃ x ∈ readSubject m C.payload, (broadcast C s now m).2 = entered C s now x.slot m ∨
      (∃ f, (broadcast C s now m).2 = (entered C s now x.slot m).count f) ∨
      ∃ k rest, Spec.recall C (entered C s now x.slot m) now x m (announcers s x.slot) = some (k, rest) ∧
        (broadcast C s now m).2 = announce C { entered C s now x.slot m with kept := rest } now k := by
  unfold broadcast
  split
  · exact .inl rfl
  rename_i x e
  split
  · exact .inl rfl
  refine .inr ⟨x, (Option.filter_eq_some_iff.1 e).1, ?_⟩
  dsimp only
  split
  · exact .inl rfl
  split
  · exact .inr (.inr ⟨_, _, ‹_›, rfl⟩)
  · exact .inr (.inl ⟨fun c => { c with whole := plus c.whole 1 }, rfl⟩)
theorem Bounded.entered (h : Bounded C s) (x : Slot) (m : Bytes) : Bounded C (entered C s now x m) := by
  have := (h.shrinks ((Shrinks.refl 0 s).thank (C := C) x m)).markHeld x
  exact ite_keeps this (this.shrinks ((Shrinks.refl 0 _).reach _))
theorem Bounded.broadcast (h : Bounded C s) (m : Bytes) : Bounded C (broadcast C s now m).2 := by
  rcases broadcast_grows C s now m with e | ⟨x, -, e | ⟨f, e⟩ | ⟨k, rest, r, e⟩⟩ <;> rw [e]
  · exact h
  · exact h.entered _ _
  · exact (h.entered _ _).shrinks ((Shrinks.refl 0 _).count f)
  have g := h.entered (now := now) x.slot m
  have sub := (unexpired_suffix C now (rest ++ [{ k with last := now, taken := [] }])).sublist
  refine ⟨⟨unexpired_le .., Nodup.sublist (sub.map _) ?_, Nodup.sublist (sub.map _) ?_⟩, g.held, g.votes, g.announced,
    g.waiting, g.wants, g.offers⟩
  · rcases recall_some r with ⟨i, old, ho, rfl, rfl⟩ | ⟨-, rfl⟩
    · exact nodup_moved _ g.kept.2.1 ho rfl
    · exact nodup_fresh (x := k) _ g.kept.2.1 (fun z hz => (of_decide_eq_true hz).1) rfl
  · rcases recall_some r with ⟨i, old, ho, rfl, rfl⟩ | ⟨-, rfl⟩
    · exact nodup_moved _ g.kept.2.2 ho rfl
    · exact nodup_fresh (x := k) _ g.kept.2.2 (fun z hz => (of_decide_eq_true hz).2) rfl
/-- The state in which a vote is remembered. -/
def counted (C : Conf) (s : State) (now p : ℕ) (x : Slot) : State := if C.me = some p then reach C s now x.view else s
theorem vote_grows (C : Conf) (s : State) (now p : ℕ) (m : Bytes) : readVote C s now p m = s ∨ ∃ x : Subject,
    readVote C s now p m = counted C s now p x.slot ∨ ∃ i v, readSubject m C.payload = some x ∧
      readVarint m x.len = some (p, i) ∧ (C.layout.part (m.drop i)).isSome ∧ p < C.n ∧ v.pinned = 0 ∧ v.message = m ∧
      readVote C s now p m = remember C (counted C s now p x.slot) now p v := by
  unfold readVote
  split
  · exact .inl rfl
  rename_i x signer i e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, e2, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  split
  · exact .inl rfl
  rename_i hn
  refine .inr ⟨x, ?_⟩
  dsimp only [counted]
  generalize (if C.me = some p then _ else _ : State) = u
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  · rename_i e3
    exact .inr ⟨i, _, e1, by rw [e2]; congr; omega, by rw [e3]; rfl, by omega, rfl, rfl, rfl⟩
theorem Shrinks.counted {c : ℕ} (h : Shrinks c s t) (p : ℕ) (x : Slot) : Shrinks c s (counted C t now p x) :=
  ite_keeps (h.reach _) h
theorem Bounded.remember (h : Bounded C s) {p : ℕ} (hp : p < C.n) {v : Vote} (hv : v.pinned = 0) :
    Bounded C (remember C s now p v) := by
  refine ⟨h.kept, h.held, fun q => ?_, fun q => ?_, h.waiting, h.wants, fun q y => ?_⟩ <;>
    simp only [Spec.remember, peer_changed] <;> split
  · rename_i e
    have := h.votes q
    rw [e.1, if_pos hp] at this ⊢
    split
    · rw [length_eraseP_of_mem (a := v) (by simp) (by simp [hv])]; simpa using this
    · simp only [length_append, length_singleton]; omega
  · exact h.votes q
  · exact h.announced q
  · exact h.announced q
  · exact h.offers q y
  · exact h.offers q y
theorem Bounded.vote (h : Bounded C s) (p : ℕ) (m : Bytes) : Bounded C (vote C s now p m) := by
  have h1 := (Shrinks.refl 0 s).heardOf (C := C) (now := now) p
  unfold Spec.vote
  rcases vote_grows C (heardOf C s now p) now p m with e | ⟨x, e | ⟨i, v, -, -, -, hp, hv, -, e⟩⟩ <;> rw [e]
  · exact h.shrinks h1
  · exact h.shrinks (h1.counted _ _)
  · exact (h.shrinks (h1.counted _ _)).remember hp hv

theorem least_spec {α : Type} (b : α → α → Bool) (l : List α) :
    (∀ y, least b l = some y → y ∈ l) ∧ (l ≠ [] → least b l ≠ none) := by
  unfold least
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [foldl_append, foldl_cons, foldl_nil]
    generalize foldl _ none l = o at ih
    cases o with
    | none => simp
    | some z =>
      have := ih.1 z rfl
      dsimp only; split <;> simp [this]
theorem lowest_of {α : Type} (b : α → α → Bool) (l : List α) :
    (∀ y, (least b l.tail).or l.head? = some y → y ∈ l) ∧ (l ≠ [] → (least b l.tail).or l.head? ≠ none) := by
  cases l with
  | nil => simp [least]
  | cons x l =>
    refine ⟨fun y e => ?_, fun _ => by simp⟩
    rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
    · exact mem_cons_of_mem _ ((least_spec b l).1 y e)
    · cases e; exact mem_cons_self
theorem countP_erase {α : Type} (q : α → Bool) {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.eraseIdx i).countP q + (if q l[i] then 1 else 0) = l.countP q := by
  rw [← (getElem_cons_eraseIdx_perm hi).countP_eq, countP_cons]
theorem Bounded.queue (h : Bounded C s) (x : Waiting) : Bounded C (queue C s now x) := by
  have key : ∀ l : List Waiting, (∀ p, l.countP (·.peer = p) ≤ C.waiting) → Bounded C { s with waiting := l } :=
    fun l hl => ⟨h.kept, h.held, h.votes, h.announced, hl, h.wants, h.offers⟩
  have other : ∀ p, (s.waiting ++ [x]).countP (·.peer = p) ≤ C.waiting + if x.peer = p then 1 else 0 := fun p => by
    have := h.waiting p
    simp only [countP_append, countP_singleton, decide_eq_true_eq]; omega
  have fine : ¬C.waiting < (s.waiting ++ [x]).countP (·.peer = x.peer) → Bounded C { s with waiting := s.waiting ++ [x] } :=
    fun a => key _ fun p => by
      have := other p
      split at this
      · rename_i e; subst e; omega
      · omega
  unfold Spec.queue; dsimp only
  split
  · rename_i i e
    obtain ⟨hi, hp⟩ := mem_filter.1 ((lowest_of _ _).1 i e)
    have hi : i < (s.waiting ++ [x]).length := mem_range.1 hi
    have hp : (s.waiting ++ [x])[i].peer = x.peer := by
      simpa [State.ask, getD_eq_getElem?_getD, getElem?_eq_getElem hi] using hp
    split
    · refine (key ((s.waiting ++ [x]).eraseIdx i) fun p => ?_).shrinks (((Shrinks.refl 0 _).drained).refuse _ _)
      have a := countP_erase (·.peer = p) hi
      have := other p
      simp only [hp, decide_eq_true_eq] at a
      omega
    · exact fine ‹_›
  · rename_i e
    refine absurd e ((lowest_of _ _).2 (ne_nil_of_mem (a := s.waiting.length) (mem_filter.2 ⟨by simp, ?_⟩)))
    simp [State.ask]
theorem asked_grows (C : Conf) (s : State) (now p : ℕ) (d salt held : Bytes) {c : ℕ} :
    Shrinks c s (asked C s now p d salt held).2 ∨ ∃ t x, Shrinks c s t ∧ t.peers.length = s.peers.length ∧ x.peer = p ∧
      (asked C s now p d salt held).2 = queue C t now x := by
  unfold asked
  split
  · exact .inl ((Shrinks.refl _ _).refuse _ _)
  rename_i x k e
  obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  dsimp only
  split
  · exact .inl (.refl _ _)
  split
  · exact .inl (ite_keeps (.refl _ _) ((Shrinks.refl _ _).refuse _ _))
  refine .inr ⟨_, _, Shrinks.stepped ((Shrinks.refl c s).of (u := { s with kept := s.kept.set k _ }) rfl ?_
    (Sublist.refl _) rfl rfl), rfl, rfl, rfl⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ho
  dsimp only
  rw [map_set]
  show (s.kept.map keptKey).set k (keptKey s.kept[k]) <+ _
  rw [← map_set, set_getElem_self]

end Refine.ChainRelay.Spec
