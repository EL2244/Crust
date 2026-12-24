import Refine.ChainRelay.Proof.FlooredSteps
/-! The floor of the price, and the length of a Fill. -/
namespace Refine.ChainRelay.Spec
namespace Floor
open Tally
variable {C : Conf} {events : List Event} {s : State} {now : ℕ}

theorem before_succ {l : ℕ} {e : Event} (h : events[l]? = some e) :
    (before C events (l + 1)).kept = (step C (before C events l) e).kept := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [before, List.take_succ_eq_append_getElem hl, run_snoc]; rfl
theorem inv_before (f : C.Fits) (h : ∀ e ∈ events, e.Small) (l : ℕ) : Inv C (before C events l) :=
  inv_run f fun e he => h e (List.mem_of_mem_take he)

theorem reads_before (f : C.Fits) (h : ∀ e ∈ events, e.Small) :
    ∀ l ≤ events.length, ∀ k ∈ (before C events l).kept, Reads C k
  | 0, _, _, hk => by cases hk
  | l + 1, hl, k, hk => by
    have ih := reads_before f h l (by omega)
    rw [before_succ (List.getElem?_eq_getElem hl)] at hk
    rcases step_kept (inv_before f h l).2.kept.2.1 ih _ k hk with ⟨x, hx, a, b, -⟩ | ⟨c, -⟩
    · rw [Reads, ← a, ← b]; exact ih x hx
    · exact c

/-- While the message m stays kept, each validator that was counted for its slot stays among the announcers. -/
theorem heard_since (f : C.Fits) (h : ∀ e ∈ events, e.Small) {m : Bytes} {j q : ℕ} (hq : q < C.n) :
    ∀ n, j + n ≤ events.length → (∀ l, j ≤ l → l ≤ j + n → ∃ y ∈ (before C events l).kept, y.message = m) →
      ∀ y ∈ (before C events (j + n)).kept, y.message = m →
        ((List.range' j n).any fun l => events[l]?.any (·.counted C (before C events l) q y.slot)) → q ∈ y.heard
  | 0, _, _, _, _, _, c => by simp at c
  | n + 1, hn, stay, y, hy, hm, c => by
    have he := List.getElem?_eq_getElem (show j + n < events.length by omega)
    have nodup := (inv_before f h (j + n)).2.kept.2.1
    rw [← Nat.add_assoc, before_succ he] at hy
    rw [List.range'_concat, List.any_append, Bool.or_eq_true] at c
    rcases c with c | c
    · rcases step_kept nodup (reads_before f h _ (by omega)) _ y hy with ⟨x, hx, a, b, d⟩ | ⟨-, new⟩
      · exact d (heard_since f h hq n (by omega) (fun l a b => stay l a (by omega)) x hx (a.trans hm) (b ▸ c))
      · obtain ⟨x, hx, e⟩ := stay (j + n) (by omega) (by omega)
        exact absurd (e.trans hm.symm) (new x hx)
    · simp only [Nat.one_mul, List.any_cons, List.any_nil, Bool.or_false, he, Option.any_some] at c
      exact counted_heard nodup hq c y hy rfl

theorem turns_state (i : ℕ) : ∀ (k : ℕ) {s : State}, Ok C s → ∀ t ∈ turnsFrom C i now k s,
    Ok C t.state ∧ t.state.kept = s.kept ∧ t.place < t.state.waiting.length
  | 0, _, _, _, ht => by cases ht
  | k + 1, s, ok, t, ht => by
    rcases List.mem_append.1 ht with c | c
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 c)
      exact ⟨ok, rfl, (next_lt s hp).1⟩
    · have ok' : Ok C (serveOne C s now) := by unfold serveOne; split; exacts [ok.answer _, ok]
      obtain ⟨a, b, d⟩ := turns_state i k ok' t c
      exact ⟨a, b.trans serveOne_kept, d⟩

theorem price_ge {k : Kept} (hn : k.heard.Nodup) (p : ℕ) {r : ℕ → Bool} (h : ∀ q < C.n, r q → q ∈ k.heard) :
    ((List.range C.n).countP fun q => q ≠ p ∧ r q) - C.faults ≤ price C k p := by
  refine Nat.sub_le_sub_right ?_ _
  rw [List.countP_eq_length_filter]
  refine (List.subperm_of_subset (l₂ := k.heard.erase p) (List.nodup_range.filter _) fun q hq => ?_).length_le.trans ?_
  · obtain ⟨a, b⟩ := List.mem_filter.1 hq
    have b := of_decide_eq_true b
    exact hn.mem_erase_iff.2 ⟨b.1, h q (List.mem_range.1 a) b.2⟩
  · rw [List.length_erase]; split <;> omega

theorem chosen_length (len : ℕ) : ∀ (l : List Bytes) (b : List Bool), l.length = b.length → (∀ x ∈ l, x.length = len) →
    (((l.zip b).filter (·.2)).flatMap (·.1)).length = b.count true * len
  | [], [], _, _ => by simp
  | x :: l, c :: b, e, h => by
    have := chosen_length len l b (by simpa using e) fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    cases c <;> simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, if_false, if_true, List.flatMap_cons,
      List.length_append, this, hx, List.count_cons, beq_self_eq_true] <;> simp [Nat.add_mul, Nat.add_comm]

theorem fill_length {k : Kept} (ok : k.Ok C) {missing : List Bool} (e : k.digests.length = missing.length) :
    (k.fill missing).length = (k.digests.length + 7) / 8 + missing.count true * k.part := by
  rw [Kept.fill, List.length_append, writeBits_length, e, chosen_length k.part _ _ (by simp [pieces])]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have : (j + 1) * k.part ≤ k.parts.length := by
    rw [ok.1, e]; exact Nat.mul_le_mul_right _ (List.mem_range.1 hj)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [List.length_take, List.length_drop]; omega
end Floor

open Floor Tally in
theorem floored {C : Conf} (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Floored C events := by
  intro i t ht k hk
  unfold turnsAt at ht
  split at ht
  swap
  · cases ht
  rename_i now he
  have hi := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨ok, kept, place⟩ := turns_state i _ ((inv_before f h i).1.search f) t ht
  have mem : k ∈ t.state.kept := List.mem_of_find?_eq_some hk
  have fit : k.digests.length = t.ask.missing.length := by
    have := List.find?_some (p := fun k : Kept => k.digest = t.ask.digest ∧ k.digests.length = t.ask.missing.length) hk
    exact (of_decide_eq_true this).2
  have okk := ok.kept k mem
  refine ⟨fun j hj stay => price_ge okk.2.2.2.2.2.2.1 _ fun q hq c => ?_, fun b hb => ?_⟩
  · have e : j + (i - j) = i := by omega
    exact heard_since f h hq (i - j) (by omega) (e.symm ▸ stay) k (e.symm ▸ (quiet_search _).kept (kept ▸ mem)) rfl c
  · have size : t.ask.digest.length = C.size := by
      rw [Turn.ask, ask_mem _ place]; exact (ok.waiting _ (List.getElem_mem place)).2.2
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans (Option.filter_eq_some_iff.1 hk').1)
    refine ⟨t.ask.missing.count true * k.part, ?_, rfl, ?_⟩
    · refine le_trans ?_ (le_max_right ..)
      rw [okk.1, fit]; exact Nat.mul_le_mul_right _ List.count_le_length
    · show (Message.fill t.ask.digest (k.fill t.ask.missing)).encode.length = _
      simp only [Message.encode, List.cons_append, List.length_cons, List.length_append, size, fill_length okk fit]
      omega

end Refine.ChainRelay.Spec
