import Refine.ChainRelay.Proof.Queued
/-! The validators that are counted for a kept certificate, exactly. -/
namespace Refine.ChainRelay.Spec
namespace Floor
open Tally Spec.Order
variable {C : Conf} {E : List Event} {s : State} {now : ℕ}

/-- y is x after the event e met s. -/
def Kin (C : Conf) (s : State) (e : Event) (x y : Kept) : Prop :=
  y.message = x.message ∧ y.slot = x.slot ∧ y.parts = x.parts ∧ y.first = x.first ∧ x.heard ⊆ y.heard ∧
    ∀ q ∈ y.heard, q ∈ x.heard ∨ e.counted C s q x.slot
/-- y is newly kept at the event e. -/
def Born (C : Conf) (s : State) (e : Event) (y : Kept) : Prop :=
  (∀ x ∈ s.kept, x.message ≠ y.message) ∧ y.heard = announcers s y.slot ∧ e = .broadcast y.first y.message ∧
    ∃ x ∈ readSubject y.message C.payload, ∃ k, cut C y.first x y.message [] = some k ∧ k.parts = y.parts ∧
      k.message = y.message
theorem Kin.refl {e : Event} (x : Kept) : Kin C s e x x := ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h⟩

theorem broadcast_exact (hn : (s.kept.map (·.slot)).Nodup) (hr : ∀ k ∈ s.kept, Reads C k) (m : Bytes) :
    ∀ y ∈ (broadcast C s now m).2.kept, (∃ x ∈ s.kept, Kin C s (.broadcast now m) x y) ∨ Born C s (.broadcast now m) y := by
  have old : ∀ y ∈ s.kept, (∃ x ∈ s.kept, Kin C s (.broadcast now m) x y) ∨ Born C s (.broadcast now m) y :=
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
        exact .inl ⟨o, List.mem_of_getElem? (Option.filter_eq_some_iff.1 hz).1, rfl, rfl, rfl, rfl, fun _ c => c,
          fun _ c => .inl c⟩
    · rename_i none
      obtain ⟨new, cutting, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      rcases List.mem_append.1 hy with c | c
      · exact old y (List.mem_of_mem_filter c)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -, h3⟩ := cut_some cutting
        obtain ⟨h4, h5, -⟩ := Tally.cut_heard cutting
        have read := (Option.filter_eq_some_iff.1 hx).1
        rw [List.mem_singleton.1 c]
        refine .inr ⟨fun z hz same => ?_, h1 ▸ h3, by rw [← h5, ← h2], x, h2 ▸ read, { k with heard := [] }, ?_, rfl, rfl⟩
        · have same : z.message = m := same.trans h2
          have : z.slot = x.slot := by simpa [Reads, same, read, eq_comm] using hr z hz
          obtain ⟨i, a, b⟩ := at_found hn hz
          rw [← this, a, Option.bind_some, b] at none
          simp [Option.filter, same] at none
        · exact (show cut C k.first x k.message [] = cut C now x m [] by rw [h5, h2]).trans h4
  · exact h₂ ▸ old

theorem noted_kept (p : ℕ) (x : Slot) : (noted C s now p x).kept = (heardBy s p x).kept := by
  obtain ⟨c, e⟩ := drained_eq (C := C) (now := now)
    { s.onPeer p fun y => { y with since := plus y.since 1 } with
      waiting := s.waiting.filter fun w => w.peer ≠ p ∨ ¬x.covers w.slot }
  unfold noted heardBy
  dsimp only
  erw [e]
  show (match s.kept.findIdx? (·.slot = x) with | some k => _ | none => _ : State).kept = _
  cases s.kept.findIdx? (·.slot = x) <;> rfl

theorem step_exact (hn : (s.kept.map (·.slot)).Nodup) (hr : ∀ k ∈ s.kept, Reads C k) (e : Event) :
    ∀ y ∈ (step C s e).kept, (∃ x ∈ s.kept, Kin C s e x y) ∨ Born C s e y := by
  have sub : (step C s e).kept ⊆ s.kept → ∀ y ∈ (step C s e).kept, (∃ x ∈ s.kept, Kin C s e x y) ∨ Born C s e y :=
    fun h y hy => .inl ⟨y, h hy, .refl y⟩
  cases e with
  | broadcast now m => exact broadcast_exact hn hr m
  | vote now p m => exact sub (quiet_vote s p m).kept
  | block now p b => exact sub (quiet_block s p b).kept
  | unplayed now p m => exact sub (quiet_unplayed s p m).kept
  | tick now => exact sub tick_kept
  | counts => exact sub fun _ h => h
  | receive now p m =>
    rcases receive_exact (C := C) (s := s) (now := now) p m with c | ⟨r, -, c, free, other, ⟨a, b, d, e, rfl⟩ | ⟨a, b, d, e, rfl⟩⟩
    · exact sub c.2
    · rcases announced_exact (C := C) (s := s.admit p) (now := now) p a b d with g | ⟨x, sh, g₁, g₂, g₃, -, -, g⟩
      · exact sub (by show (receive C s now p m).kept ⊆ _; rewrite [c, g]; exact fun _ h => h)
      · intro y hy
        have hy : y ∈ (heardBy (s.admit p) p x.slot).kept := noted_kept (C := C) (now := now) p x.slot ▸ g (c ▸ hy)
        obtain ⟨l, e₁, hl⟩ := heardBy_eq (s.admit p) p x.slot
        rw [e₁] at hy
        rcases hl y hy with h | ⟨j, hj, e₂, rfl⟩
        · exact .inl ⟨y, h, .refl y⟩
        · refine .inl ⟨j, hj, rfl, rfl, rfl, rfl, fun _ h => mem_add.2 (.inl h), fun q hq => (mem_add.1 hq).imp_right ?_⟩
          rintro rfl
          simp [Event.counted, Event.brings, e, g₁, g₂, g₃, e₂, free, other]
    · intro y hy
      have hy : y ∈ (asked C (s.admit p) now p a b d).2.kept := c ▸ hy
      rcases asked_cases (C := C) (now := now) (s.admit p) p a b d with g | g | ⟨k, x, w, u, hk, -, -, -, -, q, g⟩
      · rw [g] at hy; exact .inl ⟨y, hy, .refl y⟩
      · rw [g] at hy; exact .inl ⟨y, hy, .refl y⟩
      · have hy : y ∈ u.kept := by
          rcases g with g | ⟨i, -, g⟩ <;> rw [g] at hy
          · exact hy
          · exact (Quiet.drained (C := C) (now := now) { u with waiting := u.waiting.eraseIdx i }).kept hy
        rcases List.mem_or_eq_of_mem_set (q.kept hy) with h | rfl
        · exact .inl ⟨y, h, .refl y⟩
        · exact .inl ⟨x, List.mem_of_getElem? hk, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h⟩

theorem sent_before (f : C.Fits) (h : ∀ e ∈ E, e.Small) : ∀ l ≤ E.length, ∀ y ∈ (before C E l).kept,
    ∃ k, Sent C E y.first y.message k ∧ k.parts = y.parts ∧ k.message = y.message
  | 0, _, _, hy => by cases hy
  | l + 1, hl, y, hy => by
    have he := List.getElem?_eq_getElem (show l < E.length by omega)
    rw [before_succ he] at hy
    rcases step_exact (inv_before f h l).2.kept.2.1 (reads_before f h l (by omega)) _ y hy with
      ⟨x, hx, a, -, b, c, -⟩ | ⟨-, -, a, x, hx, k, b, c⟩
    · rw [a, b, c]; exact sent_before f h l (by omega) x hx
    · exact ⟨k, ⟨a ▸ List.getElem_mem _, x, hx, b⟩, c⟩

theorem heard_exact (f : C.Fits) (h : ∀ e ∈ E, e.Small) {m : Bytes} {j q : ℕ} (hq : q < C.n)
    (absent : ∀ y ∈ (before C E j).kept, y.message ≠ m) :
    ∀ n, j + 1 + n ≤ E.length → (∀ l, j < l → l ≤ j + 1 + n → ∃ y ∈ (before C E l).kept, y.message = m) →
      ∀ y ∈ (before C E (j + 1 + n)).kept, y.message = m → (q ∈ y.heard ↔ q ∈ announcers (before C E j) y.slot ∨
        (List.range' (j + 1) n).any fun l => E[l]?.any (·.counted C (before C E l) q y.slot))
  | 0, hn, _, y, hy, hm => by
    rw [before_succ (List.getElem?_eq_getElem (show j < E.length by omega))] at hy
    rcases step_exact (inv_before f h j).2.kept.2.1 (reads_before f h j (by omega)) _ y hy with ⟨x, hx, a, -⟩ | ⟨-, a, -⟩
    · exact absurd (a.symm.trans hm) (absent x hx)
    · simp [a]
  | n + 1, hn, stay, y, hy, hm => by
    have he := List.getElem?_eq_getElem (show j + 1 + n < E.length by omega)
    have nodup := (inv_before f h (j + 1 + n)).2.kept.2.1
    rw [← Nat.add_assoc, before_succ he] at hy
    rw [List.range'_concat, List.any_append, Bool.or_eq_true, ← or_assoc]
    simp only [Nat.one_mul, List.any_cons, List.any_nil, Bool.or_false, he, Option.any_some]
    rcases step_exact nodup (reads_before f h _ (by omega)) _ y hy with ⟨x, hx, a, b, -, -, c, d⟩ | ⟨new, -⟩
    · rw [b, ← heard_exact f h hq absent n (by omega) (fun l a b => stay l a (by omega)) x hx (a.symm.trans hm)]
      exact ⟨d q, fun g => g.elim (c ·) fun g => counted_heard nodup hq g y hy b⟩
    · obtain ⟨x, hx, e⟩ := stay (j + 1 + n) (by omega) (by omega)
      exact absurd (e.trans hm.symm) (new x hx)

theorem price_eq {k : Kept} (ok : k.Ok C) (p : ℕ) {r : ℕ → Prop} [DecidablePred r] (h : ∀ q < C.n, q ∈ k.heard ↔ r q) :
    price C k p = ((List.range C.n).countP fun q => q ≠ p ∧ r q) - C.faults := by
  have hn := ok.2.2.2.2.2.2.1
  have : (k.heard.erase p).Perm ((List.range C.n).filter fun q => q ≠ p ∧ r q) :=
    (List.perm_ext_iff_of_nodup (hn.erase p) (List.nodup_range.filter _)).2 fun q => by
      rw [hn.mem_erase_iff, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun c => have lt := ok.2.2.2.2.2.2.2 q c.2; ⟨lt, c.1, (h q lt).1 c.2⟩, fun c => ⟨c.2.1, (h q c.1).2 c.2.2⟩⟩
  rw [List.countP_eq_length_filter, ← this.length_eq, List.length_erase, price]
  split <;> rfl
end Floor

open Floor Tally in
theorem exact {C : Conf} (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Exact C events := by
  intro i t ht k hk
  unfold turnsAt at ht
  split at ht
  swap
  · cases ht
  rename_i now he
  have hi := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨ok, kept, -⟩ := turns_state i _ ((inv_before f h i).1.search f) t ht
  have mem : k ∈ t.state.kept := List.mem_of_find?_eq_some hk
  have old : k ∈ (before C events i).kept := (quiet_search _).kept (kept ▸ mem)
  refine ⟨fun j hj absent stay => price_eq (ok.kept k mem) _ fun q hq => ?_, ?_⟩
  · have e : j + 1 + (i - (j + 1)) = i := by omega
    exact heard_exact f h hq absent (i - (j + 1)) (by omega) (e.symm ▸ stay) k (e.symm ▸ old) rfl
  · obtain ⟨k', a, b, c⟩ := sent_before f h i hi.le k old
    exact ⟨k', a, b, by rw [Kept.length, Kept.length, b, c]⟩

theorem queues {C : Conf} (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Queues C events :=
  ⟨leaves f h, queued f h, paced f h, served_run f h, exact f h⟩

end Refine.ChainRelay.Spec
