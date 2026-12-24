import ExactSeeds.Proof.ReduceOffFlat
/-! # Each part, place of a gate and coin is read once -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-- The cells that no admitted call reads any more, once masks have no cells. -/
def RestDead (L : Ledger X) : Cell X → Prop
  | .kept x => L.spoils x.1 ≠ none ∨ L.owner x ≠ none
  | .fresh x => L.spoils x.1 ≠ none ∨ ∃ a, L.Att a ∧ (L.parts a).2 = x
  | .gate g k => L.spoils g.1 ≠ none ∨ ∃ a, L.low a = some g ∧ L.shown a k ≠ none
  | .mask .. => False
  | .coins b _ _ => L.spoils b ≠ none
theorem RestDead.le {L L' : Ledger X} (h : L.Le L') {c : Cell X} (d : RestDead L c) : RestDead L' c := by
  cases c with
  | kept x => exact d.imp (Ledger.ne_none_of h.spoils) h.owner
  | fresh x => exact d.imp (Ledger.ne_none_of h.spoils) fun ⟨a, t, e⟩ => ⟨a, h.att t, by rw [h.parts t.batch, e]⟩
  | gate g k => exact d.imp (Ledger.ne_none_of h.spoils) fun ⟨a, e, s⟩ => ⟨a, h.low e, Ledger.ne_none_of h.shown s⟩
  | mask x P j => exact d
  | coins b z m => exact Ledger.ne_none_of h.spoils d

/-- All cells. -/
abbrev AnyCell (X : Ctx) : Cell X → Prop := fun _ => True
/-- The cells that the values of a batch read. -/
def madeCells (b : ℕ) (r : BatchReq X.Γ.N) : Set (Cell X) :=
  {c | ∃ i, (b, i) ∉ partsOf r .kept ∧ c = .kept (b, i)} ∪
    ({c | ∃ i, (b, i) ∉ partsOf r .fresh ∧ c = .fresh (b, i)} ∪ {c | ∃ i k, c = .gate (b, i) k})
theorem takes_gatesT (b n : ℕ) : Takes (AnyCell X) (gatesT b n) {c | ∃ i k, c = .gate (b, i) k} := by
  refine Takes.readMany (fun i => {c | ∃ k, c = .gate (b, i) k}) (fun i i' ne => ?_) (fun i => ?_)
    (fun i c ⟨k, e⟩ => ⟨i, k, e⟩) _
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨k', e⟩
    cases e; exact ne rfl
  · refine Takes.each (fun k => {Cell.gate (b, i) k}) (fun k k' ne => Set.disjoint_singleton.2 fun e => ne (by cases e; rfl))
      (fun k => ?_) fun k => Set.singleton_subset_iff.2 ?_
    · exact Takes.call_in (z := Cell.gate (b, i) k) rfl
    · exact ⟨k, rfl⟩
theorem takes_madeT (b : ℕ) (r : BatchReq X.Γ.N) (y : Nonces) : Takes (AnyCell X) (madeT b r y) (madeCells b r) := by
  refine Takes.bind ?_ (Takes.readMany (fun i => {c | (b, i) ∉ partsOf r .kept ∧ c = Cell.kept (b, i)}) (fun i i' ne => ?_)
      (fun i => ?_) (fun i c e => by exact ⟨i, e⟩) _) fun k =>
    Takes.bind ?_ (Takes.readMany (fun i => {c | (b, i) ∉ partsOf r .fresh ∧ c = Cell.fresh (b, i)}) (fun i i' ne => ?_)
      (fun i => ?_) (fun i c e => by exact ⟨i, e⟩) _) fun f =>
    (Takes.bind (Set.disjoint_empty _) (takes_gatesT b _) fun g => Takes.pure _ _).mono (Set.union_empty _).subset
  · rw [Set.disjoint_left]
    rintro _ ⟨i, -, rfl⟩ (⟨i', -, e⟩ | ⟨i', k, e⟩) <;> cases e
  · rw [Set.disjoint_left]
    rintro _ ⟨-, rfl⟩ ⟨-, e⟩
    cases e; exact ne rfl
  · split_ifs with m
    · exact Takes.pure _ _
    · exact Takes.call_in ⟨m, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, -, rfl⟩ ⟨i', k, e⟩
    cases e
  · rw [Set.disjoint_left]
    rintro _ ⟨-, rfl⟩ ⟨-, e⟩
    cases e; exact ne rfl
  · split_ifs with m
    · exact Takes.pure _ _
    · exact Takes.call_in ⟨m, rfl⟩
/-- The cells that the nonces of a batch read. -/
def nonceCells (L : Ledger X) (r : BatchReq X.Γ.N) : Set (Cell X) :=
  {c | (∃ x ∈ partsOf r .kept, L.owner x = none ∧ c = .kept x) ∨ ∃ x ∈ partsOf r .fresh, c = .fresh x}
theorem takes_noncesT (L : Ledger X) (y : Nonces) (b : ℕ) (r : BatchReq X.Γ.N) (hn : ∀ k, (partsOf r k).Nodup) :
    Takes (AnyCell X) (noncesT L y b r) (nonceCells L r) := by
  refine (Takes.each (fun i : Fin r.attempts.length => {c | L.owner r.attempts[i].1 = none ∧ c = .kept r.attempts[i].1} ∪
    ({.fresh r.attempts[i].2} ∪ ∅)) (fun i j ne => ?_) (fun i => ?_) fun i => ?_).map _
  · rw [Set.disjoint_left]
    rintro _ (⟨-, rfl⟩ | rfl | ⟨⟨⟩⟩) (⟨-, e⟩ | e | ⟨⟨⟩⟩)
    · have e' : r.attempts[i.val].1 = r.attempts[j.val].1 := by injection e
      exact ne (Fin.ext ((idxOf_kept (hn _) i.2).symm.trans (e' ▸ idxOf_kept (hn _) j.2)))
    · cases e
    · cases e
    · have e' : r.attempts[i.val].2 = r.attempts[j.val].2 := by injection e
      exact ne (Fin.ext ((idxOf_fresh (hn _) i.2).symm.trans (e' ▸ idxOf_fresh (hn _) j.2)))
  · refine Takes.bind ?_ ?_ fun k => Takes.bind (Set.disjoint_empty _) (Takes.call_in rfl) fun f => Takes.pure _ _
    · rw [Set.disjoint_left]
      rintro _ ⟨-, rfl⟩ (e | ⟨⟨⟩⟩)
      cases e
    · cases L.owner r.attempts[i].1 with
      | none => exact Takes.call_in ⟨rfl, rfl⟩
      | some a => exact Takes.pure _ _
  · rintro _ (⟨o, rfl⟩ | rfl | ⟨⟨⟩⟩)
    · exact .inl ⟨_, kept_mem i.2, o, rfl⟩
    · exact .inr ⟨_, fresh_mem i.2, rfl⟩

/-- An admitted call reads only cells that nothing has read, and no later call reads them. -/
theorem once_rest (x : VCall X) (L : Ledger X) (y : Nonces) (w : L.Wf) (h : L.Allowed x) :
    Once (AnyCell X) (flat x L y) {c | ¬ RestDead L c} fun r => {c | ¬ RestDead (L.record x r.1) c} := by
  have out (t : Takes (AnyCell X) (flat x L y) ∅) :
      Once (AnyCell X) (flat x L y) {c | ¬ RestDead L c} fun r => {c | ¬ RestDead (L.record x r.1) c} :=
    t.once (fun _ e => e.elim) (fun r _ d => d.le (h.le r.1)) fun _ _ e => e.elim
  cases x with
  | settle a msg => exact out (Takes.pure _ _)
  | mark a side w' c v => exact out (Takes.pure _ _)
  | release a c => exact out (Takes.pure _ _)
  | shift a side c δ => exact out ((Takes.sample _ _).map _)
  | go b r z named =>
    obtain ⟨nb, -, hn, hp, -, hf⟩ := id h
    have live (k : Item) (x : Name) (m : x ∈ partsOf r k) : L.spoils x.1 = none := by
      have := hp k x m
      split_ifs at this with q
      · exact not_not.1 fun s => w.spoils _ s (q ▸ nb)
      · exact this.2
    refine Takes.once (S := nonceCells L r) ((takes_noncesT L y b r hn).map _) ?_ (fun r _ d => d.le (h.le r.1)) ?_
    · rintro _ (⟨x, m, o, rfl⟩ | ⟨x, m, rfl⟩) (d | d)
      · exact d (live _ x m)
      · exact d o
      · exact d (live _ x m)
      · obtain ⟨a, t, e⟩ := d
        exact hf x m a t e
    · rintro u _ (⟨x, m, o, rfl⟩ | ⟨x, m, rfl⟩)
      · exact .inr (by rw [Ledger.go_owner, if_pos m]; exact Option.some_ne_none _)
      · obtain ⟨l, e⟩ := of_mem_fresh m
        exact .inr ⟨(b, (partsOf r .fresh).idxOf x), (Ledger.go_att L).2 (.inl ⟨rfl, l⟩), by rw [Ledger.go_parts_self L l, e]⟩
  | low a g w' c P =>
    obtain ⟨-, -, -, -, s, -, ap⟩ := id h
    refine Takes.once (S := {z | ∃ k, k ∈ P ∧ L.shown a k = none ∧ z = .gate g k}) ?_ ?_ (fun r _ d => d.le (h.le r.1)) ?_
    · refine (Takes.each (fun k => {z | k ∈ P ∧ L.shown a k = none ∧ z = Cell.gate g k}) (fun k k' ne => ?_) (fun k => ?_)
        fun k z e => by exact ⟨k, e⟩).map _
      · rw [Set.disjoint_left]
        rintro _ ⟨-, -, rfl⟩ ⟨-, -, e⟩
        cases e; exact ne rfl
      · split_ifs with m
        · exact Takes.call_in ⟨m.1, m.2, rfl⟩
        · exact Takes.pure _ _
    · rintro _ ⟨k, m, n, rfl⟩ (d | ⟨a', e, d⟩)
      · exact d s
      · by_cases q : a' = a
        · exact d (q ▸ n)
        · exact d (ap k m a' q e)
    · rintro r _ ⟨k, m, n, rfl⟩
      exact .inr ⟨a, by simp [Ledger.record], by simp [Ledger.record, Ledger.merge, m, n]⟩
  | spoil b r =>
    obtain ⟨q, s, u⟩ := id h
    have own (a : Name) (t : L.Att a) (e : a.1 = b) : (L.parts a).1 ∈ partsOf r .kept ∧ (L.parts a).2 ∈ partsOf r .fresh := by
      obtain ⟨r', q', l⟩ := t
      obtain rfl : r' = r := Option.some.inj (q'.symm.trans (e ▸ q))
      rw [Ledger.parts_eq q' l]
      exact ⟨kept_mem l, fresh_mem l⟩
    refine Takes.once (S := madeCells b r ∪ ({c | ∃ z m, c = .coins b z m} ∪ ∅)) ?_ ?_ (fun r _ d => d.le (h.le r.1)) ?_
    · simp only [flat]
      cases L.batch b with
      | none => exact Takes.pure _ _
      | some e =>
        refine Takes.bind ?_ (takes_madeT b r y) fun m => Takes.bind (Set.disjoint_empty _) (Takes.call_in ⟨_, _, rfl⟩)
          fun ω => Takes.then (Takes.sample _ _) fun ζ => Takes.pure _ _
        rw [Set.disjoint_left]
        rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, k, rfl⟩) (⟨z, m, e⟩ | ⟨⟨⟩⟩) <;> cases e
    · rintro _ ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩ | ⟨i, k, rfl⟩) | ⟨z, m, rfl⟩ | ⟨⟨⟩⟩)
      · rintro (d | d)
        · exact d s
        · obtain ⟨a, o⟩ := Option.ne_none_iff_exists'.1 d
          obtain ⟨t, e⟩ := w.owner _ a o
          exact n (e ▸ (own a t (w.unused_kept u t (by rw [e]))).1)
      · rintro (d | ⟨a, t, e⟩)
        · exact d s
        · exact n (e ▸ (own a t (w.unused_fresh u t (by rw [e]))).2)
      · rintro (d | ⟨a, e, -⟩)
        · exact d s
        · exact w.unused_gate u rfl e
      · exact fun d => d s
    · have z (v) : (L.record (.spoil b r) v).spoils b ≠ none := by simp [Ledger.record]
      rintro v _ ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩ | ⟨i, k, rfl⟩) | ⟨z', m, rfl⟩ | ⟨⟨⟩⟩)
      · exact .inl (z _)
      · exact .inl (z _)
      · exact .inl (z _)
      · exact z _
end ExactSeeds.Proof.Reduce
