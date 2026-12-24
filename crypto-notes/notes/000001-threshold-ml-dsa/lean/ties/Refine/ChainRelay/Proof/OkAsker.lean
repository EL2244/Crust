import Refine.ChainRelay.Proof.OkHolder
/-! The steps of the asker keep the parts of the state fitting. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

theorem Ok.deliver (h : Ok C s) {p : ℕ} (hp : p < 2 ^ 32) (m : Bytes) : Ok C (deliver C s now p m) := by
  have h1 := h.admit hp
  unfold Spec.deliver
  refine Ok.emit ?_ _
  split
  · exact h1
  rename_i w e
  obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 e
  have hn : p < C.n := by have := (Option.filter_eq_some_iff.1 hx).2; simp at this; exact this.2.2
  split
  · exact h1.mark _ _
  rename_i hg
  refine h1.onWant w fun y hy ⟨a, b, c, d, e, g, i⟩ => ⟨a, b, c, ?_, ?_, ?_, by simpa using i⟩
  · rw [want_eq hy] at hg; simpa [add, hg] using nodup_add d p
  · simpa [or_imp, forall_and] using ⟨e, hn⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact g q hq
    · rw [List.mem_singleton.1 hq]; exact hn
theorem Want.Ok.blocked {x : Want} (h : x.Ok C) (now p : ℕ) : (x.blocked now p).Ok C := by
  obtain ⟨a, b, c, d, e, g, i⟩ := h
  unfold Want.blocked; dsimp only
  split <;> exact ⟨a, b, c, d, e, fun q hq => g q (List.mem_of_mem_filter hq), (List.length_filter_le ..).trans i⟩
theorem Ok.filterAsks (h : Ok C s) (q : Waiting → Bool) : Ok C { s with waiting := s.waiting.filter q } :=
  h.of rfl rfl h.wants h.kept fun _ => List.mem_of_mem_filter
theorem Ok.block (h : Ok C s) {p : ℕ} (hp : p < 2 ^ 32) (b : Bool) : Ok C (block C s now p b) := by
  have h1 := (h.admit hp).onPeer p (f := fun x => { x with blocked := b }) fun _ => id
  unfold Spec.block; dsimp only
  split
  · exact h1
  have h2 := (h1.onPeer p (f := fun x => { x with votes := x.votes.filter (now < ·.pinned) })
    fun _ hy => ⟨fun v hv => hy.1 v (List.mem_of_mem_filter hv), hy.2⟩).filterAsks (·.peer ≠ p)
  have h3 := h2.drained (now := now)
  refine h3.withWants fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact (h3.wants y hy).blocked _ _
theorem Want.Ok.filterOffers {x : Want} (h : x.Ok C) (q : Offer → Bool) :
    ({ x with offers := x.offers.filter q } : Want).Ok C :=
  ⟨fun o ho => h.1 o (List.mem_of_mem_filter ho), h.2.1.sublist (List.filter_sublist.map _), h.2.2⟩
theorem Ok.withdraw (h : Ok C s) (p : ℕ) (x : Slot) : Ok C (withdraw s p x) := by
  have h1 := h.onPeer p (f := fun y => { y with announced := y.announced.filter (· ≠ x) }) fun _ => id
  unfold Spec.withdraw; dsimp only
  split
  · exact h1
  split
  · exact foldl_keeps (P := Ok C) (fun _ _ _ ht => ht.mark _ _) _
      (h1.withWants fun y hy => h.wants y (List.mem_of_mem_eraseIdx hy))
  · refine h1.onWant _ fun y hy hk => ?_
    rw [want_eq (s := s) hy]; exact hk.filterOffers _
theorem Ok.trim (h : Ok C s) (p : ℕ) : Ok C (trim C s p) :=
  foldl_keeps (P := Ok C) (fun _ _ _ ht => ht.withdraw _ _) _ h
theorem Want.Ok.hear {x : Want} (h : x.Ok C) {o : Offer} (ho : o.Ok C) (due : ℕ) : (x.hear o due).Ok C := by
  unfold Want.hear
  split
  · rename_i k e
    obtain ⟨y, hy, e⟩ := findIdx?_getElem e
    refine h.onOffer k (f := fun old => { (if old.digest = o.digest then old else { o with running := old.running }) with
      fresh := true }) fun old e' hk => ?_
    obtain rfl : y = old := by rw [hy] at e'; exact Option.some.inj e'
    split
    · exact ⟨hk, rfl⟩
    · exact ⟨ho, (of_decide_eq_true e).symm⟩
  · rename_i e
    refine ⟨by simpa [or_imp, forall_and] using ⟨h.1, ho⟩, ?_, h.2.2⟩
    rw [List.findIdx?_eq_none_iff] at e
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.2.1, by simp, fun a ha b hb => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]; simpa using e y hy
theorem Ok.join (h : Ok C s) (x : Slot) : Ok C (join s x).2 := by
  unfold Spec.join; split
  · exact h
  · exact h.withWants fun y hy => (mem_insertBy.1 hy).elim (· ▸ Want.ok_new x) (h.wants y)
/-- The first steps of rule 3: the announcer's covered asks go, and it counts among the announcers of the slot. -/
def noted (C : Conf) (s : State) (now p : ℕ) (x : Slot) : State :=
  let s₁ := s.onPeer p fun y => { y with since := plus y.since 1 }
  let s₂ := drained C { s₁ with waiting := s₁.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot } now
  match s₂.kept.findIdx? (·.slot = x) with
  | some k => { s₂ with kept := s₂.kept.modify k fun y => { y with heard := add y.heard p } }
  | none => s₂
/-- The offer is recorded and listed. -/
def listed (s : State) (o : Offer) (x : Slot) (due : ℕ) : State :=
  ((join s x).2.onWant (join s x).1 (·.hear o due)).onPeer o.peer fun y => { y with announced := addSlot y.announced x }
theorem announced_cases (C : Conf) (s : State) (now p : ℕ) (subject frame digest : Bytes) :
    (announced C s now p subject frame digest).2 = s ∨ ∃ x shape, C.layout.shape frame = some shape ∧ p < C.n ∧
      ((announced C s now p subject frame digest).2 = noted C s now p x ∨
       (announced C s now p subject frame digest).2 = trim C (listed (noted C s now p x)
        { peer := p, subject, frame, digest, shape } x (after now C.grace)) p) := by
  cases e : (readSubject subject C.payload).bind fun x => (C.layout.shape frame).map (x, ·) with
  | none => exact .inl (by simp only [announced, e])
  | some a =>
    obtain ⟨x, shape⟩ := a
    by_cases hn : x.epoch ≠ C.epoch ∨ C.n ≤ p
    · exact .inl (by simp only [announced, e, hn, if_true])
    obtain ⟨y, -, e'⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨sh, hs, e'⟩ := Option.map_eq_some_iff.1 e'
    cases e'
    refine .inr ⟨x.slot, shape, hs, by omega, ?_⟩
    have : announced C s now p subject frame digest = if (noted C s now p x.slot).holds x.slot then
        (true, noted C s now p x.slot) else (true, trim C (listed (noted C s now p x.slot)
          { peer := p, subject, frame, digest, shape } x.slot (after now C.grace)) p) := by
      simp only [announced, e, hn, if_false]; rfl
    rw [this]; split
    · exact .inl rfl
    · exact .inr rfl
theorem Ok.noted (h : Ok C s) {p : ℕ} (hp : p < C.n) (x : Slot) : Ok C (noted C s now p x) := by
  have k := ((h.onPeer p (f := fun y => { y with since := plus y.since 1 }) fun _ => id).filterAsks
    fun w => w.peer ≠ p ∨ ¬x.covers w.slot).drained (now := now)
  unfold Spec.noted; dsimp only
  split
  · refine k.withKept (forall_modify k.kept fun y _ ⟨a, b, c, d, e, g, i, j⟩ => ⟨a, b, c, d, e, g, nodup_add i p, ?_⟩)
    exact fun q hq => (mem_add.1 hq).elim (j q) (· ▸ hp)
  · exact k
theorem Ok.listed (h : Ok C s) {o : Offer} (ho : o.Ok C) (x : Slot) (due : ℕ) : Ok C (listed s o x due) :=
  ((h.join x).onWant _ fun _ _ hy => hy.hear ho _).onPeer _ fun _ => id
theorem Ok.announced (f : C.Fits) (h : Ok C s) (p : ℕ) {subject frame digest : Bytes} (h1 : subject.length < 2 ^ 32)
    (h2 : frame.length < 2 ^ 32) (h3 : digest.length = C.size) : Ok C (announced C s now p subject frame digest).2 := by
  rcases announced_cases C s now p subject frame digest with e | ⟨x, shape, hs, hp, e | e⟩ <;> rw [e]
  · exact h
  · exact h.noted hp x
  · exact ((h.noted hp x).listed ⟨hp, f.layout.shape _ _ hs, h1, h2, h3⟩ _ _).trim p
theorem Ok.failed (h : Ok C s) (p : ℕ) (d : Bytes) : Ok C (failed s now p d) := by
  unfold Spec.failed
  split
  · exact h
  rename_i w k _
  have h1 := h.onWant w (f := (·.onOffer k fun o => { o with opened := none, running := false }))
    fun _ _ hx => hx.onOffer k fun _ _ ho => ⟨ho, rfl⟩
  dsimp only
  split
  · exact h1
  split
  · exact (h1.mark _ _).onWant w fun _ _ => id
  · exact h1.mark _ _
theorem Ok.filled (h : Ok C s) {p : ℕ} (hp : p < 2 ^ 32) (d sent : Bytes) : Ok C (filled C s now p d sent).2 := by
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
    have h1 := h.onWant w (f := (·.onOffer k fun y => { y with opened := none, running := false, answer := some (C.hash m) }))
      fun _ _ hx => hx.onOffer k fun _ _ ho => ⟨ho, rfl⟩
    dsimp only
    exact (h1.count _).deliver hp m
theorem Ok.turn (h : Ok C s) (x : Option ℕ) : Ok C { s with turn := x } := h.of rfl rfl h.wants h.kept fun _ => id
theorem Ok.heed (h : Ok C s) (p : ℕ) : Ok C (heed C s now p) := by
  unfold Spec.heed
  dsimp only
  split
  · exact ((h.turn _).onPeer p (f := fun y => { y with heard := after now C.timeout }) fun _ => id).emit _
  · exact h.turn _
theorem admit_lt (s : State) (p : ℕ) : p < (s.admit p).peers.length := by
  simp only [State.admit, List.length_append, List.length_replicate]; omega
theorem Ok.receive (f : C.Fits) (h : Ok C s) {p : ℕ} (hp : p < 2 ^ 32) {m : Bytes} (hm : m.length < 2 ^ 32) :
    Ok C (receive C s now p m) := by
  have h1 := h.admit hp
  unfold Spec.receive
  split
  · exact h.deliver hp m
  dsimp only
  split
  · exact h1
  have h2 : ∀ r : Bool × State, Ok C r.2 → Ok C (if r.1 then r.2 else r.2.count fun c =>
      { c with malformed := plus c.malformed 1 }) := fun r hr => by
    split
    · exact hr
    · exact hr.count _
  refine h2 _ ?_
  split
  · rename_i subject frame digest e; have := decode_fields e
    have h3 := h1.announced (now := now) f p (subject := subject) (frame := frame) (by omega) (by omega) this.1
    dsimp only
    split
    · exact h3.heed p
    · exact h3
  · rename_i e; exact h1.asked (admit_lt s p) (decode_fields e) _ _
  · exact h1.filled hp _ _
  · exact h1.failed _ _
  · exact h1

end Refine.ChainRelay.Spec
