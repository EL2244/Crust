import RobustTables.Statement.Counts

/-! # The queue of late parties bounds the number of events

The queue is split into a front and a back that holds faulty parties alone. A party that joins by an event stands in the back. An entry of the back leaves only
while an honest entry with more stays stands in the front. So each faulty party has a bound on its future events, and the sum of these bounds falls at each event. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
namespace Queue
variable {H : Type} {f s : ℕ} {C : Finset H}

/-- The queue is a front `u` and a back `v` of faulty parties, and honest entries have at most `s` stays. -/
structure Split (C : Finset H) (s : ℕ) (L : Line H) (u v : List H) : Prop where
  eq : L.queue = u ++ v
  named : L.named ⊆ C
  nodup : L.queue.Nodup
  apart : ∀ i ∈ L.queue, i ∉ L.named
  back : ∀ i ∈ v, i ∈ C
  stays : ∀ i ∈ u, i ∉ C → L.stays i ≤ s

/-- A bound on the future events of one party. -/
def left (s : ℕ) (L : Line H) (v : List H) (i : H) : ℕ :=
  if i ∈ L.named then 0 else if i ∈ v then s - L.stays i else max 1 (s - L.stays i)

theorem add_sum_le {g g' : H → ℕ} {i : H} {c : ℕ} (hi : i ∈ C) (h : c + g i ≤ g' i) (h' : ∀ j ∈ C, j ≠ i → g j ≤ g' j) :
    c + ∑ j ∈ C, g j ≤ ∑ j ∈ C, g' j := by
  rw [← add_sum_erase C g hi, ← add_sum_erase C g' hi, ← add_assoc]
  exact add_le_add h (sum_le_sum fun j hj => h' j (mem_of_mem_erase hj) (ne_of_mem_erase hj))

/-- A queue beyond its bound holds an honest entry, which stands in the front. -/
theorem Split.honest {L : Line H} {u v : List H} (h : Split C s L u v) (hC : #C ≤ f) (hf : f < #L.named + L.queue.length) :
    ∃ i ∈ u, i ∉ C := by
  by_contra hn
  have hq : ∀ i ∈ L.queue, i ∈ C := fun i hi => by
    rw [h.eq, List.mem_append] at hi
    rcases hi with hi | hi
    · by_contra hc
      exact hn ⟨i, hi, hc⟩
    · exact h.back i hi
  have hd : Disjoint L.named L.queue.toFinset :=
    disjoint_right.2 fun i hi => h.apart i (List.mem_toFinset.1 hi)
  have hs : L.named ∪ L.queue.toFinset ⊆ C := union_subset h.named fun i hi => hq i (List.mem_toFinset.1 hi)
  have := card_le_card hs
  rw [card_union_of_disjoint hd, List.toFinset_card_of_nodup h.nodup] at this
  omega

theorem Split.trim {L : Line H} {u v : List H} (h : Split C s L u v) (hC : #C ≤ f) :
    ∃ u' v', Split C s (L.trim f) u' v' ∧ ∀ i, left s (L.trim f) v' i ≤ left s L v i := by
  unfold Line.trim
  split_ifs with hf
  swap
  · exact ⟨u, v, h, fun _ => le_rfl⟩
  set P : H → Bool := fun i => decide (∀ l ∈ L.queue, L.stays i ≤ L.stays l) with hP
  have hsub : (L.queue.eraseP P).Sublist L.queue := List.eraseP_sublist
  by_cases hu : ∃ a ∈ u, P a = true
  · obtain ⟨a, ha, hPa⟩ := hu
    refine ⟨u.eraseP P, v, ⟨?_, h.named, h.nodup.sublist hsub, fun i hi => h.apart i (hsub.subset hi), h.back,
      fun i hi => h.stays i (List.mem_of_mem_eraseP hi)⟩, fun _ => le_rfl⟩
    show L.queue.eraseP P = _
    rw [h.eq, List.eraseP_append_left hPa v ha]
  · have hu' : ∀ a ∈ u, ¬ P a = true := fun a ha hPa => hu ⟨a, ha, hPa⟩
    refine ⟨u, v.eraseP P, ⟨?_, h.named, h.nodup.sublist hsub, fun i hi => h.apart i (hsub.subset hi),
      fun i hi => h.back i (List.mem_of_mem_eraseP hi), h.stays⟩, fun i => ?_⟩
    · show L.queue.eraseP P = _
      rw [h.eq, List.eraseP_append_right v hu']
    · obtain ⟨a, ha, haC⟩ := h.honest hC hf
      have has := h.stays a ha haC
      show (if i ∈ L.named then 0 else if i ∈ v.eraseP P then s - L.stays i else max 1 (s - L.stays i)) ≤
        if i ∈ L.named then 0 else if i ∈ v then s - L.stays i else max 1 (s - L.stays i)
      by_cases hn : i ∈ L.named
      · simp [hn]
      by_cases hv : i ∈ v.eraseP P
      · simp [hn, hv, List.mem_of_mem_eraseP hv]
      by_cases hv' : i ∈ v
      · have hPi : P i = true := by
          by_contra hc
          exact hv ((List.mem_eraseP_of_neg hc).2 hv')
        have h1 : ∀ l ∈ L.queue, L.stays i ≤ L.stays l := of_decide_eq_true hPi
        have h2 : ¬ ∀ l ∈ L.queue, L.stays a ≤ L.stays l := fun hc => hu' a ha (decide_eq_true hc)
        push Not at h2
        obtain ⟨l, hl, hl'⟩ := h2
        have := h1 l hl
        simp only [hn, hv, hv', if_true, if_false]
        omega
      · simp [hn, hv, hv']

theorem Split.step {L : Line H} {u v : List H} (h : Split C s L u v) (hC : #C ≤ f) (x : Fault H) (hx : x.party ∈ C) :
    ∃ u' v', Split C s (L.step f x) u' v' ∧
      (if x.party ∈ L.named ∨ x.party ∈ L.queue then 0 else 1) + ∑ i ∈ C, left s (L.step f x) v' i ≤ ∑ i ∈ C, left s L v i := by
  have hv : ∀ i ∈ v, i ∈ L.queue := fun i hi => by rw [h.eq]; exact List.mem_append_right _ hi
  have hu : ∀ i ∈ u, i ∈ L.queue := fun i hi => by rw [h.eq]; exact List.mem_append_left _ hi
  cases x with
  | named i =>
    have hs : Split C s { L with named := insert i L.named, queue := L.queue.erase i } (u.filter (· != i)) (v.filter (· != i)) := by
      refine ⟨?_, insert_subset hx h.named, h.nodup.erase i, fun j hj => ?_, fun j hj => h.back j (List.mem_of_mem_filter hj),
        fun j hj => h.stays j (List.mem_of_mem_filter hj)⟩
      · show L.queue.erase i = _
        rw [h.nodup.erase_eq_filter, h.eq, List.filter_append]
      · have hj' := (h.nodup.mem_erase_iff).1 hj
        exact fun hc => (mem_insert.1 hc).elim hj'.1 (h.apart j hj'.2)
    obtain ⟨u', v', hs', hle⟩ := hs.trim hC
    refine ⟨u', v', hs', le_trans (Nat.add_le_add_left (sum_le_sum fun j _ => hle j) _) (add_sum_le hx ?_ fun j _ hj => ?_)⟩
    · simp only [Fault.party, left, mem_insert_self, if_true]
      by_cases hn : i ∈ L.named
      · simp [hn]
      by_cases hq : i ∈ L.queue
      · simp [hq]
      have : i ∉ v := fun hc => hq (hv i hc)
      simp [hn, hq, this]
    · have hj' : j ≠ i := hj
      simp [left, hj']
  | late i =>
    by_cases hi : i ∈ L.named ∨ i ∈ L.queue
    · simp only [Line.step, Fault.party, hi, if_true]
      exact ⟨u, v, h, by simp⟩
    simp only [Line.step, Fault.party, hi, if_false]
    have hn : i ∉ L.named := fun hc => hi (.inl hc)
    have hq : i ∉ L.queue := fun hc => hi (.inr hc)
    have hs : Split C s { L with queue := L.queue ++ [i], stays := update L.stays i (L.stays i + 1) } u (v ++ [i]) := by
      refine ⟨?_, h.named, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hjC => ?_⟩
      · show L.queue ++ [i] = _
        rw [h.eq, List.append_assoc]
      · exact List.Nodup.append h.nodup (List.nodup_singleton i) (by simpa using hq)
      · rcases List.mem_append.1 hj with hj | hj
        · exact h.apart j hj
        · rw [List.mem_singleton.1 hj]; exact hn
      · rcases List.mem_append.1 hj with hj | hj
        · exact h.back j hj
        · rw [List.mem_singleton.1 hj]; exact hx
      · have : j ≠ i := fun hc => hq (hc ▸ hu j hj)
        show update L.stays i (L.stays i + 1) j ≤ s
        rw [update_of_ne this]; exact h.stays j hj hjC
    obtain ⟨u', v', hs', hle⟩ := hs.trim hC
    refine ⟨u', v', hs', le_trans (Nat.add_le_add_left (sum_le_sum fun j _ => hle j) _) (add_sum_le hx ?_ fun j _ hj => ?_)⟩
    · have : i ∉ v := fun hc => hq (hv i hc)
      simp only [Fault.party, left, hn, this, if_false, List.mem_append, List.mem_singleton, or_true, if_true, update_self]
      omega
    · have hj' : j ≠ i := hj
      simp [left, hj']

theorem events_le (hC : #C ≤ f) (l : List (Fault H)) : ∀ (L : Line H) (u v : List H), Split C s L u v → (∀ x ∈ l, x.party ∈ C) →
    L.events f l ≤ ∑ i ∈ C, left s L v i := by
  induction l with
  | nil => intro L u v _ _; simp [Line.events]
  | cons x l ih =>
    intro L u v h hl
    obtain ⟨u', v', h', hle⟩ := h.step hC x (hl x List.mem_cons_self)
    exact le_trans (Nat.add_le_add_left (ih _ u' v' h' fun y hy => hl y (List.mem_cons_of_mem _ hy)) _) hle

theorem sum_left_le (hC : #C ≤ f) (L : Line H) (v : List H) : ∑ i ∈ C, left s L v i ≤ max 1 s * f := by
  refine le_trans (sum_le_card_nsmul C _ (max 1 s) fun i _ => ?_) ?_
  · unfold left
    split_ifs <;> omega
  · rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hC
end Queue

theorem events : Events := by
  intro H f C L l hC hn hq ha _ hl
  refine ⟨fun hb => ?_, fun s hs hh => ?_⟩
  · have := (Queue.events_le (s := 0) hC l L [] L.queue ⟨rfl, hn, hq, ha, hb, by simp⟩ hl).trans (Queue.sum_left_le hC L _)
    simpa using this
  · have := (Queue.events_le (s := s) hC l L L.queue [] ⟨by simp, hn, hq, ha, by simp, fun i _ hi => hh i hi⟩ hl).trans
      (Queue.sum_left_le hC L _)
    rwa [max_eq_right hs] at this

end RobustTables
