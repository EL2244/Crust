import ExactSeeds.Proof.ReduceOffTools
import ExactSeeds.Proof.ReduceRecord
/-! # Each mask is read once -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-- The cells that hold masks. -/
def Cell.IsMask : Cell X → Prop
  | .mask .. => True
  | _ => False
/-- The masks that no admitted call reads any more. -/
def MaskDead (L : Ledger X) : Cell X → Prop
  | .mask x P _ => L.spoils x.1 ≠ none ∨ match P with
    | .low => L.shift x false ≠ none
    | .kept => ∃ a, L.Att a ∧ (L.parts a).1 = x ∧ L.shift a true ≠ none
    | .fresh => ∃ a, L.Att a ∧ (L.parts a).2 = x ∧ L.shift a true ≠ none
  | _ => False
theorem MaskDead.le {L L' : Ledger X} (h : L.Le L') {c : Cell X} (d : MaskDead L c) : MaskDead L' c := by
  cases c with
  | mask x P j =>
    refine d.imp (Ledger.ne_none_of h.spoils) fun d => ?_
    cases P with
    | low => exact Ledger.ne_none_of h.shift d
    | kept =>
      obtain ⟨a, t, e, s⟩ := d
      exact ⟨a, h.att t, by rw [h.parts t.batch, e], Ledger.ne_none_of h.shift s⟩
    | fresh =>
      obtain ⟨a, t, e, s⟩ := d
      exact ⟨a, h.att t, by rw [h.parts t.batch, e], Ledger.ne_none_of h.shift s⟩
  | _ => exact d

/-! ## Programs that read no mask -/

section Out
variable (L : Ledger X) (y : Nonces) (b : ℕ) (r : BatchReq X.Γ.N)
theorem mask_gatesT (n : ℕ) : Takes Cell.IsMask (gatesT (X := X) b n) ∅ := by
  refine Takes.readMany_out (fun i => Takes.each_out fun k => ?_) _
  exact Takes.call_out (z := Cell.gate (b, i) k) id _
theorem mask_madeT : Takes Cell.IsMask (madeT b r y) ∅ := by
  refine Takes.then (Takes.readMany_out (fun i => ?_) _) fun k => Takes.then (Takes.readMany_out (fun i => ?_) _) fun f =>
    Takes.then (mask_gatesT b _) fun g => Takes.pure _ _
  all_goals split_ifs
  · exact Takes.pure _ _
  · exact Takes.call_out id _
  · exact Takes.pure _ _
  · exact Takes.call_out id _
theorem mask_placesT (x : Name) (P : Part) : Takes Cell.IsMask (placesT L y x P) ∅ := by
  unfold placesT
  cases L.batch x.1 with
  | none => exact Takes.pure _ _
  | some e => exact Takes.then (mask_madeT y _ _) fun m => Takes.then (Takes.call_out id _) fun ω => Takes.pure _ _
theorem mask_allPlacesT (a : Name) : Takes Cell.IsMask (allPlacesT L y a) ∅ :=
  Takes.then (mask_placesT L y _ _) fun _ => Takes.then (mask_placesT L y _ _) fun _ =>
    Takes.then (mask_placesT L y _ _) fun _ => Takes.pure _ _
theorem mask_noncesT : Takes Cell.IsMask (noncesT L y b r) ∅ := by
  refine (Takes.each_out fun i => Takes.then ?_ fun k => Takes.then (Takes.call_out id _) fun f => Takes.pure _ _).map _
  cases L.owner r.attempts[i].1 with
  | none => exact Takes.call_out id _
  | some a => exact Takes.pure _ _
end Out

/-! ## Programs that read masks -/

/-- The cells of the masks of one part. -/
def maskCells (x : Name) (P : Part) : Set (Cell X) := {c | ∃ j, c = .mask x P j}
theorem maskCells_apart {x x' : Name} {P P' : Part} (h : ¬ (x = x' ∧ P = P')) :
    Disjoint (maskCells (X := X) x P) (maskCells x' P') := by
  rw [Set.disjoint_left]
  rintro _ ⟨j, rfl⟩ ⟨j', e⟩
  cases e; exact h ⟨rfl, rfl⟩
theorem takes_maskT (x : Name) (P : Part) : Takes Cell.IsMask (maskT (X := X) x P) (maskCells x P) := by
  refine Takes.readMany (fun j => {Cell.mask x P j}) (fun i j ne => Set.disjoint_singleton.2 fun e => ne (by cases e; rfl))
    (fun j => ?_) (fun j => Set.singleton_subset_iff.2 ?_) _
  · exact Takes.call_in (z := Cell.mask x P j) rfl
  · exact ⟨j, rfl⟩
theorem takes_masksT (b : ℕ) (r : BatchReq X.Γ.N) :
    Takes Cell.IsMask (masksT b r) {c | ∃ i P j, c = .mask (b, i) P j} := by
  refine Takes.readMany (fun i => {c | ∃ P j, c = .mask (b, i) P j}) (fun i i' ne => ?_) (fun i => ?_)
    (fun i c ⟨P, j, e⟩ => ⟨i, P, j, e⟩) _
  · rw [Set.disjoint_left]
    rintro _ ⟨P, j, rfl⟩ ⟨P', j', e⟩
    cases e; exact ne rfl
  · refine (Takes.bind (S' := maskCells (b, i) .kept ∪ (maskCells (b, i) .fresh ∪ ∅)) ?_ (takes_maskT _ .low) fun l =>
      Takes.bind ?_ (takes_maskT _ .kept) fun k => Takes.bind (Set.disjoint_empty _) (takes_maskT _ .fresh) fun f =>
        Takes.pure _ _).mono ?_
    · simp only [Set.union_empty, Set.disjoint_union_right]
      exact ⟨maskCells_apart (by simp), maskCells_apart (by simp)⟩
    · rw [Set.union_empty]; exact maskCells_apart (by simp)
    · rintro c (⟨j, e⟩ | ⟨j, e⟩ | ⟨j, e⟩ | ⟨⟨⟩⟩) <;> exact ⟨_, j, e⟩
/-- The masks that Shift reads on a side. -/
def sideCells (L : Ledger X) (a : Name) : Bool → Set (Cell X)
  | false => maskCells a .low
  | true => maskCells (L.parts a).1 .kept ∪ maskCells (L.parts a).2 .fresh
theorem takes_sideT (L : Ledger X) (a : Name) (side : Bool) : Takes Cell.IsMask (sideT L a side) (sideCells L a side) := by
  cases side with
  | false => exact (takes_maskT a .low).map _
  | true =>
    exact Takes.bind (maskCells_apart (by simp)) (takes_maskT _ .kept) fun k =>
      (Takes.bind (Set.disjoint_empty _) (takes_maskT _ .fresh) fun f => Takes.pure _ _).mono (Set.union_empty _).subset

/-- An admitted call reads only masks that nothing has read, and no later call reads them. -/
theorem once_masks (x : VCall X) (L : Ledger X) (y : Nonces) (w : L.Wf) (h : L.Allowed x) :
    Once Cell.IsMask (lazily x L y) {c | ¬ MaskDead L c} fun r => {c | ¬ MaskDead (L.record x r.1) c} := by
  have out (t : Takes Cell.IsMask (lazily x L y) ∅) :
      Once Cell.IsMask (lazily x L y) {c | ¬ MaskDead L c} fun r => {c | ¬ MaskDead (L.record x r.1) c} :=
    t.once (fun _ e => e.elim) (fun r _ d => d.le (h.le r.1)) fun _ _ e => e.elim
  cases x with
  | go b r z named => exact out ((mask_noncesT L y b r).map _)
  | settle a msg => exact out (Takes.pure _ _)
  | mark a side w' c v => exact out (Takes.pure _ _)
  | release a c => exact out (Takes.pure _ _)
  | low a g w' c P =>
    refine out ((Takes.each_out fun k => ?_).map _)
    split_ifs
    · exact Takes.call_out id _
    · exact Takes.pure _ _
  | spoil b r =>
    refine Takes.once (S := {c | ∃ i P j, c = .mask (b, i) P j}) ?_ ?_ (fun r _ d => d.le (h.le r.1)) ?_
    · simp only [lazily]
      cases L.batch b with
      | none => exact Takes.pure _ _
      | some e =>
        exact Takes.then (mask_madeT y b r) fun m => Takes.then (Takes.call_out id _) fun ω =>
          (Takes.bind (Set.disjoint_empty _) (takes_masksT b r) fun ζ => Takes.pure _ _).mono (Set.union_empty _).subset
    · rintro _ ⟨i, P, j, rfl⟩ (d | d)
      · exact d h.2.1
      · cases P with
        | low => exact d (w.unused_shift h.2.2 rfl)
        | kept =>
          obtain ⟨a, -, e, s⟩ := d
          exact h.2.2 (by simpa [e] using (w.settled_used (w.shift a true s).1).2.1)
        | fresh =>
          obtain ⟨a, -, e, s⟩ := d
          exact h.2.2 (by simpa [e] using (w.settled_used (w.shift a true s).1).2.2)
    · rintro r _ ⟨i, P, j, rfl⟩
      exact .inl (by simp [Ledger.record])
  | shift a side c δ =>
    obtain ⟨s, o, -, n⟩ := id h
    have live := w.settled_live s
    have t := (w.settled a s).1
    refine Takes.once (S := sideCells L a side) ?_ ?_ (fun r _ d => d.le (h.le r.1)) ?_
    · exact Takes.then (mask_allPlacesT L y a) fun p =>
        (Takes.bind (Set.disjoint_empty _) (takes_sideT L a side) fun ζ => Takes.pure _ _).mono (Set.union_empty _).subset
    · cases side with
      | false =>
        rintro _ ⟨j, rfl⟩ (d | d)
        · exact d live.1
        · exact d n
      | true =>
        rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) (d | ⟨a', t', e, s'⟩)
        · exact d live.2.1
        · exact s' (w.owns_unique (w.owns_of_shift s') o e ▸ n)
        · exact d live.2.2
        · exact s' (w.once a' a t' t e ▸ n)
    · intro r
      cases side with
      | false =>
        rintro _ ⟨j, rfl⟩
        exact .inr (by simp [Ledger.record])
      | true =>
        rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact .inr ⟨a, t, rfl, by simp [Ledger.record]⟩
end ExactSeeds.Proof.Reduce
