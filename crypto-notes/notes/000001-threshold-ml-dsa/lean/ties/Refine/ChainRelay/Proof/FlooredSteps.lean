import Refine.ChainRelay.Proof.Priced
/-! What each event does to the kept certificates and to the validators that are counted for them. -/
namespace Refine.ChainRelay.Spec.Floor
open Tally
variable {C : Conf} {s t : State} {now : ℕ}

/-- The slot of a kept certificate is that of its message. -/
def Reads (C : Conf) (k : Kept) : Prop := (readSubject k.message C.payload).map (·.slot) = some k.slot
/-- y is x at a later time. -/
def Same (x y : Kept) : Prop := x.message = y.message ∧ x.slot = y.slot ∧ x.heard ⊆ y.heard
def Heirs (l m : List Kept) : Prop := ∀ y ∈ m, ∃ x ∈ l, Same x y

theorem Same.refl (x : Kept) : Same x x := ⟨rfl, rfl, fun _ h => h⟩
theorem Heirs.of {l m : List Kept} (h : m ⊆ l) : Heirs l m := fun y hy => ⟨y, h hy, .refl y⟩
theorem Heirs.sub {l m n : List Kept} (h : Heirs l m) (g : n ⊆ m) : Heirs l n := fun y hy => h y (g hy)
theorem Heirs.from {l m n : List Kept} (h : Heirs m n) (g : m ⊆ l) : Heirs l n :=
  fun y hy => let ⟨x, a, b⟩ := h y hy; ⟨x, g a, b⟩

theorem heirs_heardBy (p : ℕ) (x : Slot) : Heirs s.kept (heardBy s p x).kept := by
  obtain ⟨l, e, h⟩ := heardBy_eq s p x
  rw [e]
  intro y hy
  rcases h y hy with c | ⟨j, hj, -, rfl⟩
  · exact ⟨y, c, .refl y⟩
  · exact ⟨j, hj, rfl, rfl, fun _ c => mem_add.2 (.inl c)⟩

theorem heirs_announced (p : ℕ) (subject frame d : Bytes) : Heirs s.kept (announced C s now p subject frame d).2.kept := by
  rcases announced_steps (C := C) (now := now) s p subject frame d with e | ⟨x, shape, t, -, -, q, e | ⟨u, w, due, a, -, b⟩⟩
  · rw [e]; exact .of fun _ h => h
  · rw [e]; exact (heirs_heardBy p x.slot).from q.kept
  · exact ((heirs_heardBy p x.slot).from q.kept).sub fun _ h => a.kept (b.kept h)

theorem heirs_asked (p : ℕ) (d salt held : Bytes) : Heirs s.kept (asked C s now p d salt held).2.kept := by
  rcases asked_cases (C := C) (now := now) s p d salt held with e | e | ⟨k, x, w, u, hk, -, -, -, -, q, e⟩
  · rw [e]; exact .of fun _ h => h
  · rw [e]; exact .of fun _ h => h
  · have h : Heirs s.kept u.kept := Heirs.sub (m := (took s k x w).kept) (fun y hy => by
      rcases List.mem_or_eq_of_mem_set hy with c | rfl
      · exact ⟨y, c, .refl y⟩
      · exact ⟨x, List.mem_of_getElem? hk, rfl, rfl, fun _ c => c⟩) q.kept
    rcases e with e | ⟨i, -, e⟩ <;> rw [e]
    · exact h
    · exact h.sub (Quiet.drained (C := C) (now := now) { u with waiting := u.waiting.eraseIdx i }).kept

theorem answer_kept (i : ℕ) : (answer C s now i).kept = s.kept := by
  obtain ⟨a, e⟩ := drained_eq (C := C) (now := now) (if (s.ask i).peer < C.n then
    { s with waiting := s.waiting.eraseIdx i, cycle := cycleOf C s (s.ask i).peer }
    else { s with waiting := s.waiting.eraseIdx i, outer := cycleOf C s (s.ask i).peer })
  unfold answer
  dsimp only
  rw [e]
  split
  · split <;> rfl
  · split <;> split <;> rfl
theorem serveOne_kept : (serveOne C s now).kept = s.kept := by
  unfold serveOne; split; exacts [answer_kept _, rfl]
theorem tick_kept : (tick C s now).kept ⊆ s.kept :=
  iterate_keeps (P := fun t : State => t.kept ⊆ s.kept) (fun _ h => by rw [serveOne_kept]; exact h) _ _ (quiet_search s).kept

/-- Two items of a list with distinct keys that have one key are one item. -/
theorem at_found {l : List Kept} (h : (l.map (·.slot)).Nodup) {x : Kept} (hx : x ∈ l) :
    ∃ k, l.findIdx? (·.slot = x.slot) = some k ∧ l[k]? = some x := by
  cases e : l.findIdx? (·.slot = x.slot) with
  | none => simpa using List.findIdx?_eq_none_iff.1 e x hx
  | some k =>
    obtain ⟨y, a, b⟩ := findIdx?_getElem e
    have := List.inj_on_of_nodup_map h (List.mem_of_getElem? a) hx (by simpa using b)
    exact ⟨k, rfl, this ▸ a⟩

/-- After a broadcast each kept certificate was kept before, or its message is new to the store. -/
theorem broadcast_kept (hn : (s.kept.map (·.slot)).Nodup) (hr : ∀ k ∈ s.kept, Reads C k) (m : Bytes) :
    ∀ y ∈ (broadcast C s now m).2.kept, (∃ x ∈ s.kept, Same x y) ∨ (Reads C y ∧ ∀ x ∈ s.kept, x.message ≠ y.message) := by
  have old : ∀ y ∈ s.kept, (∃ x ∈ s.kept, Same x y) ∨ (Reads C y ∧ ∀ x ∈ s.kept, x.message ≠ y.message) :=
    fun y hy => .inl ⟨y, hy, .refl y⟩
  unfold broadcast; split
  · exact old
  rename_i x hx
  split
  · exact old
  extract_lets s₁ s₂
  have h₀ : (thank C s x.slot m).kept = s.kept := by unfold thank; split <;> rfl
  have h₁ : s₁.kept = s.kept := by rw [← h₀]; unfold s₁ markHeld; split_ifs <;> rfl
  have h₂ : s₂.kept = s.kept := by
    unfold s₂; split
    · exact h₁
    · rw [← h₁]; unfold reach; split_ifs <;> rfl
  clear_value s₂
  split
  · exact h₂ ▸ old
  split
  · rename_i k rest e
    intro y hy
    have hy : y ∈ rest ++ [{ k with last := now, taken := [] }] := unexpired_sub _ hy
    unfold Spec.recall at e
    rw [h₂] at e
    split at e
    · rename_i o i e'
      obtain ⟨j, -, e'⟩ := Option.bind_eq_some_iff.1 e'
      obtain ⟨z, hz, e'⟩ := Option.map_eq_some_iff.1 e'
      cases e'; cases e
      rcases List.mem_append.1 hy with c | c
      · exact old y (List.mem_of_mem_eraseIdx c)
      · rw [List.mem_singleton.1 c]
        exact .inl ⟨o, List.mem_of_getElem? (Option.filter_eq_some_iff.1 hz).1, rfl, rfl, fun _ c => c⟩
    · rename_i none
      obtain ⟨new, cutting, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      rcases List.mem_append.1 hy with c | c
      · exact old y (List.mem_of_mem_filter c)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := cut_some cutting
        have read := (Option.filter_eq_some_iff.1 hx).1
        rw [List.mem_singleton.1 c]
        refine .inr ⟨by simp [Reads, h1, h2, read], fun z hz same => ?_⟩
        have same : z.message = m := same.trans h2
        have : z.slot = x.slot := by simpa [Reads, same, read, eq_comm] using hr z hz
        obtain ⟨i, a, b⟩ := at_found hn hz
        rw [← this, a, Option.bind_some, b] at none
        simp [Option.filter, same] at none
  · exact h₂ ▸ old

theorem step_kept (hn : (s.kept.map (·.slot)).Nodup) (hr : ∀ k ∈ s.kept, Reads C k) (e : Event) :
    ∀ y ∈ (step C s e).kept, (∃ x ∈ s.kept, Same x y) ∨ (Reads C y ∧ ∀ x ∈ s.kept, x.message ≠ y.message) := by
  have heirs : Heirs s.kept (step C s e).kept → ∀ y ∈ (step C s e).kept,
      (∃ x ∈ s.kept, Same x y) ∨ (Reads C y ∧ ∀ x ∈ s.kept, x.message ≠ y.message) := fun h y hy => .inl (h y hy)
  cases e with
  | broadcast now m => exact broadcast_kept hn hr m
  | vote now p m => exact heirs (.of (quiet_vote s p m).kept)
  | block now p b => exact heirs (.of (quiet_block s p b).kept)
  | unplayed now p m => exact heirs (.of (quiet_unplayed s p m).kept)
  | tick now => exact heirs (.of tick_kept)
  | counts => exact heirs (.of fun _ h => h)
  | receive now p m =>
    refine heirs ?_
    rcases receive_cases (C := C) (now := now) s p m with q | ⟨a, b, d, -, q⟩ | ⟨a, b, d, -, q⟩
    · exact .of q.kept
    · exact (heirs_announced (s := s.admit p) p a b d).sub q.kept
    · exact (heirs_asked (s := s.admit p) p a b d).sub q.kept

theorem tagged_relay {m : Bytes} (h : Tagged 0x80 [] m) : isRelay m := by
  cases m with
  | nil => simp [Tagged] at h
  | cons b m =>
    have : byte 0x80 = b := by simpa [Tagged, List.isPrefixOf] using h
    subst this
    simp [isRelay, at?]
    decide

/-- An announcement that rule 3 counts puts its sender among the announcers of the kept slot. -/
theorem counted_heard (hn : (s.kept.map (·.slot)).Nodup) {q : ℕ} (hq : q < C.n) {slot : Slot} {e : Event}
    (h : e.counted C s q slot) : ∀ y ∈ (step C s e).kept, y.slot = slot → q ∈ y.heard := by
  unfold Event.counted at h
  split at h
  swap
  · cases h
  rename_i subject frame d brings
  simp only [decide_eq_true_eq, Option.any_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨x, hx, epoch, rfl⟩, ⟨shape, hs⟩, free, other⟩ := h
  cases e <;> simp only [Event.brings, reduceCtorEq] at brings
  rename_i now p m
  split at brings
  swap
  · cases brings
  subst p
  have relay := tagged_relay (decode_fields brings).2.2.1
  have e1 : (step C s (.receive now q m)).kept = (announced C (s.admit q) now q subject frame d).2.kept := by
    simp only [step, receive, relay, not_true, if_false, admit_peer, free, other, or_self, brings, Bool.false_eq_true]
    split <;> split <;> first | exact (heed_same ..).1 | rfl
  have e2 : (announced C (s.admit q) now q subject frame d).2.kept ⊆ (noted C (s.admit q) now q x.slot).kept := by
    have : announced C (s.admit q) now q subject frame d = if (noted C (s.admit q) now q x.slot).holds x.slot then
        (true, noted C (s.admit q) now q x.slot) else (true, trim C (listed (noted C (s.admit q) now q x.slot)
          { peer := q, subject, frame, digest := d, shape } x.slot (after now C.grace)) q) := by
      simp only [announced, hx, hs, Option.bind_some, Option.map_some, epoch, ne_eq, not_true, Nat.not_le.2 hq, or_self,
        if_false]; rfl
    rw [this]; split
    · exact fun _ c => c
    · generalize noted C (s.admit q) now q x.slot = u
      exact fun _ c => (quiet_join u x.slot).1.kept ((quiet_trim (C := C) (listed u _ x.slot _) q).kept c)
  intro y hy same
  have hy := e2 (e1 ▸ hy)
  obtain ⟨c, e3⟩ := drained_eq (C := C) (now := now)
    { (s.admit q).onPeer q fun y => { y with since := plus y.since 1 } with
      waiting := s.waiting.filter fun w => w.peer ≠ q ∨ ¬x.slot.covers w.slot }
  have e4 : (noted C (s.admit q) now q x.slot).kept = (heardBy s q x.slot).kept := by
    unfold noted heardBy
    dsimp only
    erw [e3]
    show (match s.kept.findIdx? (·.slot = x.slot) with | some k => _ | none => _ : State).kept = _
    cases s.kept.findIdx? (·.slot = x.slot) <;> rfl
  rw [e4, heardBy] at hy
  cases e5 : s.kept.findIdx? (·.slot = x.slot) with
  | none =>
    rw [e5] at hy
    simpa [same] using List.findIdx?_eq_none_iff.1 e5 y hy
  | some k =>
    rw [e5] at hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < s.kept.length := by simpa using hj
    obtain ⟨hk, hk', -⟩ := List.findIdx?_eq_some_iff_getElem.1 e5
    rw [List.getElem_modify] at same ⊢
    by_cases c : k = j
    · rw [if_pos c]; exact mem_add.2 (.inr rfl)
    · rw [if_neg c] at same
      refine absurd ((List.Nodup.getElem_inj_iff hn (hi := by simpa using hk) (hj := by simpa using hj')).1 ?_) c
      simpa [same] using hk'

end Refine.ChainRelay.Spec.Floor
