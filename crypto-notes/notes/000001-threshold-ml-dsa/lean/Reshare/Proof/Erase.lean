import Reshare.Statement.Erase

/-! The invariant behind the claim on no loss. -/

namespace Reshare.Erase

variable {K P : Type} [DecidableEq K] [DecidableEq P]

/-- The status is safe for a place whose echo is out. -/
def Safe (s : Setup K P) (st : State K P) (k : K) (i : P) (v : Status) : Prop :=
  v = .echoed ∨ v = .marked ∨ v = .broken ∨ st.early k i = true ∨
    ∃ k', st.trigger k' = true ∧ s.order k < s.order k'

/-- A place whose echo is out keeps its share, is faulty, or is outranked by a trigger. A mark and a
trigger each show that all echoes are out. -/
structure Inv (s : Setup K P) (st : State K P) : Prop where
  kept : ∀ k, ∀ i ∈ s.member k, st.sent k i = true → Safe s st k i (st.place k i)
  mark : ∀ k i, st.place k i = .marked → ∀ j ∈ s.member k, st.sent k j = true
  whole : ∀ k, st.trigger k = true → ∀ j ∈ s.member k, st.sent k j = true
  seen : ∀ k i, st.exposed k i = true →
    st.place k i = .broken ∨ st.early k i = true ∨ st.trigger k = true
  top : ∃ k, Top s st k

/-- Some committee has passed its bound. -/
def Over (s : Setup K P) (st : State K P) : Prop := ∃ k, s.f k < (exposed s st k).card

omit [DecidableEq P] in
theorem inv_start (s : Setup K P) (first : K) : Inv s (start first : State K P) := by
  refine ⟨?_, ?_, ?_, ?_, first, ?_, ?_⟩ <;> simp [start, Safe]
  all_goals (intros; simp_all)

theorem set_true {t : K → P → Bool} {k k' : K} {i i' : P} (h : t k' i' = true) :
    set t k i true k' i' = true := by
  unfold set; split <;> simp [h]

theorem inv_put {s : Setup K P} {st : State K P} (h : Inv s st) (k : K) (i : P) (v : Status)
    (h1 : i ∈ s.member k → st.sent k i = true → Safe s st k i v)
    (h2 : v = .marked → ∀ j ∈ s.member k, st.sent k j = true)
    (h3 : st.place k i = .broken → v = .broken) : Inv s (st.put k i v) := by
  refine ⟨?_, ?_, h.whole, ?_, h.top⟩
  · intro k' i' hm hs
    by_cases e : k' = k ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simpa [State.put, set, Safe] using h1 hm hs
    · simpa [State.put, set, e, Safe] using h.kept k' i' hm hs
  · intro k' i' hp
    by_cases e : k' = k ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      exact h2 (by simpa [State.put, set] using hp)
    · exact h.mark k' i' (by simpa [State.put, set, e] using hp)
  · intro k' i' hx
    by_cases e : k' = k ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rcases h.seen k' i' hx with q | q | q
      · exact Or.inl (by simpa [State.put, set] using h3 q)
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr q)
    · simpa [State.put, set, e] using h.seen k' i' hx

theorem inv_send {s : Setup K P} {st : State K P} (h : Inv s st) (k : K) (i : P)
    (h1 : i ∈ s.member k → Safe s st k i (st.place k i)) :
    Inv s { st with sent := set st.sent k i true } := by
  refine ⟨?_, fun k' i' hp j hj => set_true (h.mark k' i' hp j hj),
    fun k' ht j hj => set_true (h.whole k' ht j hj), h.seen, h.top⟩
  intro k' i' hm hs
  by_cases e : k' = k ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e
    exact h1 hm
  · exact h.kept k' i' hm (by simpa [set, e] using hs)

omit [DecidableEq K] [DecidableEq P] in
/-- A place that holds no echoed share is safe in any status once an echo is out in its name. -/
theorem unsent_or {s : Setup K P} {st : State K P} (h : Inv s st) {k : K} {i : P}
    (hs : st.place k i = .keyed ∨ st.place k i = .computed ∨ st.place k i = .stored) (v : Status) :
    i ∈ s.member k → st.sent k i = true → Safe s st k i v := by
  intro hm hsent
  rcases h.kept k i hm hsent with e | e | e | e | e
  · rcases hs with hs | hs | hs <;> simp [hs] at e
  · rcases hs with hs | hs | hs <;> simp [hs] at e
  · rcases hs with hs | hs | hs <;> simp [hs] at e
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

omit [DecidableEq P] in
theorem inv_fire {s : Setup K P} {st : State K P} (h : Inv s st) (k : K)
    (hk : ∀ j ∈ s.member k, st.sent k j = true) : Inv s (st.fire k) := by
  have mono : ∀ k', st.trigger k' = true → (st.fire k).trigger k' = true := by
    intro k' e
    by_cases q : k' = k <;> simp [State.fire, q, e]
  refine ⟨?_, h.mark, ?_, ?_, ?_⟩
  · intro k' i' hm hsent
    rcases h.kept k' i' hm hsent with e | e | e | e | ⟨k'', e, lt⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k'', mono _ e, lt⟩)))
  · intro k' ht
    by_cases q : k' = k
    · subst q; exact hk
    · exact h.whole k' (by simpa [State.fire, q] using ht)
  · intro k' i' hx
    rcases h.seen k' i' hx with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (mono _ e))
  · obtain ⟨t, ht, hmax⟩ := h.top
    by_cases le : s.order k ≤ s.order t
    · refine ⟨t, mono _ ht, ?_⟩
      intro k' hk'
      by_cases q : k' = k
      · subst q; exact le
      · exact hmax k' (by simpa [State.fire, q] using hk')
    · refine ⟨k, by simp [State.fire], ?_⟩
      intro k' hk'
      by_cases q : k' = k
      · subst q; exact Nat.le_refl _
      · have := hmax k' (by simpa [State.fire, q] using hk')
        omega

/-- Exposure only grows. -/
theorem exposed_mono {s : Setup K P} {m : Bool} {st st' : State K P} (a : Action K P)
    (hs : step s m st a = some st') (k : K) (i : P) (h : st.exposed k i = true) :
    st'.exposed k i = true := by
  cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
    first | exact h | exact set_true h

theorem over_step {s : Setup K P} {m : Bool} {st st' : State K P} (a : Action K P)
    (hs : step s m st a = some st') (h : Over s st) : Over s st' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, hk.trans_le (Finset.card_le_card ?_)⟩
  intro i hi
  simp only [exposed, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, exposed_mono a hs k i hi.2⟩

theorem inv_step {s : Setup K P} (hT : ∀ k, s.f k < s.T k) {st st' : State K P} (h : Inv s st)
    (a : Action K P) (hs : step s true st a = some st') : Inv s st' ∨ Over s st' := by
  by_cases over : Over s st
  · exact Or.inr (over_step a hs over)
  left
  cases a with
  | compute k i =>
    simp only [step] at hs
    split at hs
    · next c => cases hs; exact inv_put h k i _ (unsent_or h (Or.inl c) _) (by simp) (by simp [c])
    · cases hs
  | store k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs; exact inv_put h k i _ (unsent_or h (Or.inr (Or.inl c)) _) (by simp) (by simp [c])
    · cases hs
  | drop k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      exact inv_put h k i _ (unsent_or h c _) (by simp)
        (by rcases c with c | c | c <;> simp [c])
    · cases hs
  | echo k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      exact inv_send (inv_put h k i .echoed (fun _ _ => Or.inl rfl) (by simp) (by simp [c])) k i
        (fun _ => Or.inl (by simp [State.put, set]))
    · cases hs
  | mark k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      exact inv_put h k i _ (fun _ _ => Or.inr (Or.inl rfl)) (fun _ => c.2) (by simp [c.1])
    · cases hs
  | read k i =>
    simp only [step] at hs
    cases hs
    have mono : ∀ k' i', st.early k' i' = true →
        set st.early k i (st.early k i || !st.trigger k) k' i' = true := by
      intro k' i' e
      unfold set
      split
      · next c => obtain ⟨rfl, rfl⟩ := c; simp [e]
      · exact e
    refine ⟨?_, h.mark, h.whole, ?_, h.top⟩
    · intro k' i' hm hsent
      rcases h.kept k' i' hm hsent with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mono _ _ e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · intro k' i' hx
      by_cases e : k' = k ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := e
        cases ht : st.trigger k' with
        | true => exact Or.inr (Or.inr rfl)
        | false => exact Or.inr (Or.inl (by simp [set]))
      · rcases h.seen k' i' (by simpa [set, e] using hx) with q | q | q
        · exact Or.inl q
        · exact Or.inr (Or.inl (mono _ _ q))
        · exact Or.inr (Or.inr q)
  | control k i =>
    simp only [step] at hs
    cases hs
    have g := inv_put h k i .broken (fun _ _ => Or.inr (Or.inr (Or.inl rfl))) (by simp) (by simp)
    refine ⟨g.kept, g.mark, g.whole, ?_, g.top⟩
    intro k' i' hx
    by_cases e : k' = k ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      exact Or.inl (by simp [State.put, set])
    · exact g.seen k' i' (by simpa [set, e, State.put] using hx)
  | loseDisk k i =>
    simp only [step] at hs
    cases hs
    exact inv_put h k i .broken (fun _ _ => Or.inr (Or.inr (Or.inl rfl))) (by simp) (by simp)
  | falseEcho k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      refine inv_send h k i fun hm => ?_
      rcases h.seen k i c with q | q | q
      · exact Or.inr (Or.inr (Or.inl q))
      · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
      · exact h.kept k i hm (h.whole k q i hm)
    · cases hs
  | certify k =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      refine inv_fire h k ?_
      simp only [canCertify, Bool.or_eq_true, decide_eq_true_eq, if_true] at c
      rcases c with c | c
      · by_contra none
        refine over ⟨k, ((hT k).trans_le c).trans_le (Finset.card_le_card ?_)⟩
        intro i hi
        simp only [exposed, Finset.mem_filter] at hi ⊢
        rcases hi.2 with q | q
        · exact ⟨hi.1, q⟩
        · exact absurd (h.mark k i q) none
      · exact c
    · cases hs
  | forge k other =>
    simp only [step] at hs
    split at hs
    · next c => exact absurd ⟨other, c⟩ over
    · cases hs
  | see k i =>
    simp only [step] at hs
    split at hs
    · next c =>
      cases hs
      refine ⟨?_, ?_, h.whole, ?_, h.top⟩
      · intro k' i' hm hsent
        by_cases e : i' = i ∧ s.order k' < s.order k ∧ st.place k' i' ≠ .broken
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, c, e.2.1⟩)))
        · simpa only [if_neg e, Safe] using h.kept k' i' hm hsent
      · intro k' i' hp
        by_cases e : i' = i ∧ s.order k' < s.order k ∧ st.place k' i' ≠ .broken
        · simp only [if_pos e] at hp; cases hp
        · exact h.mark k' i' (by simpa only [if_neg e] using hp)
      · intro k' i' hx
        rcases h.seen k' i' hx with q | q | q
        · exact Or.inl (by simp [q])
        · exact Or.inr (Or.inl q)
        · exact Or.inr (Or.inr q)
    · cases hs

theorem inv_run {s : Setup K P} (hT : ∀ k, s.f k < s.T k) (moves : List (Action K P)) :
    ∀ {st st' : State K P}, Inv s st ∨ Over s st → run s true st moves = some st' →
      Inv s st' ∨ Over s st' := by
  induction moves with
  | nil => intro st st' h hs; simp only [run] at hs; cases hs; exact h
  | cons a as ih =>
    intro st st' h hs
    simp only [run] at hs
    cases e : step s true st a with
    | none => simp [e] at hs
    | some mid =>
      refine ih ?_ (by simpa [e] using hs)
      rcases h with h | h
      · exact inv_step hT h a e
      · exact Or.inr (over_step a e h)

theorem claim : Claim := by
  intro K P _ _ s first moves st hs hT hf
  rcases inv_run hT moves (Or.inl (inv_start s first)) hs with h | ⟨k, hk⟩
  · refine ⟨h.top, fun k hk => ?_⟩
    have sub : s.member k ⊆ holders s st k ∪ faulty s st k := by
      intro i hi
      simp only [holders, faulty, Finset.mem_union, Finset.mem_filter]
      rcases h.kept k i hi (h.whole k hk.1 i hi) with e | e | e | e | ⟨k', e, lt⟩
      · exact Or.inl ⟨hi, by simp [e, Status.holds]⟩
      · exact Or.inl ⟨hi, by simp [e, Status.holds]⟩
      · exact Or.inr ⟨hi, Or.inl e⟩
      · exact Or.inr ⟨hi, Or.inr e⟩
      · have := hk.2 k' e
        omega
    refine ⟨sub, fun hc => ?_⟩
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  · have := hf k
    omega

end Reshare.Erase
