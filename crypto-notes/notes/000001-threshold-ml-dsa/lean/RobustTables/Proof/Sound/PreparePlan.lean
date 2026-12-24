import RobustTables.Proof.Sound.Stays

/-! # Progress: the steps of one batch -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (key : Key) (g : X.Fixed) (Z : X.Cheats)

/-- The attempts that were counted, and those of the batch that may still be counted, are at most `n`. -/
def Budget (b : Name) (n : ℕ) (s : X.State) : Prop :=
  s.2.1.desk.book.tries + #{a ∈ (X.attempts b).toFinset | a ∉ s.2.1.desk.book.committed} ≤ n
/-- What the moves for the batch `b` leave alone in the state of the holders. -/
structure Near (b : Name) (s t : X.State) : Prop where
  fresh : ∀ b' ≠ b, Fresh b' s → Fresh b' t
  mark : ∀ j y, X.batch y ≠ b → t.2.1.desk.book.mark j y = s.2.1.desk.book.mark j y
  took : ∀ j a, X.batch (.attempt a) ≠ b → t.2.1.desk.book.took j a = s.2.1.desk.book.took j a
  answered : t.2.1.answered = s.2.1.answered
  budget : ∀ n, Budget b n s → Budget b n t
/-- The same with the record of the network. -/
def Inside (b : Name) (u u' : Both' Z) : Prop := Near b u.2 u'.2 ∧ ∀ b' ≠ b, u'.1.roots b' = u.1.roots b'
/-- The Commits that were formed and the roots stay. -/
def Same (u u' : Both' Z) : Prop := u'.2.1.formed = u.2.1.formed ∧ u'.1.roots = u.1.roots
/-- The items are named, and nobody holds them. -/
structure Unheld (b : Name) (s : X.State) : Prop where
  named : ∀ y ∈ X.items b, s.1.names (some y) ≠ none
  marks : ∀ j, ∀ y ∈ X.items b, s.2.1.desk.book.mark j y = none
  committed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.2.1.desk.committed
  summed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.1.summed
  chosen : s.1.chosen b = none
  spoiled : b ∉ s.1.spoiled
/-- The party has formed the Commits of honest code, and `r` is their root. -/
def Rooted (b : Name) (j : p.Party) (r : Dig) (s : X.State) : Prop := (∀ a ∈ X.leaves b j, (s.1.formed j a).2 = g.honest C' key s.1 s.2.2 a j) ∧
  r = g.early (.root b j ((X.leaves b j).map fun a => g.early (.leaf a j (s.1.formed j a).1 (s.1.formed j a).2)))
/-- The kits and coins are free at all honest preparers. -/
def Others (b : Name) (W : X.Held) : Prop := ∀ y ∈ X.items b, (∀ a, y ≠ .attempt a) → ∀ j ∈ X.crew b \ C, W.desk.book.mark j y = some .free
/-- All honest preparers are ready. -/
structure Readied (b : Name) (s : X.State) : Prop where
  stage : ∀ j ∈ X.crew b \ C, s.1.stage j b = .ready
  named : ∀ y ∈ X.items b, s.1.names (some y) ≠ none
  others : Others C b s.2.1
  marks : ∀ j, ∀ a ∈ X.attempts b, s.2.1.desk.book.mark j (.attempt a) = none
  committed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.2.1.desk.committed
  summed : ∀ a ∈ X.attempts b, ∀ j, (j, a) ∉ s.1.summed
  chosen : s.1.chosen b = none
/-- All honest preparers have sent Commit on the attempt, and wait for its commitment. -/
def Waiting (b a : Name) (W : X.Held) : Prop := ∀ j ∈ X.crew b \ C,
  W.desk.book.mark j (.attempt a) = some .waits ∧ (j, a) ∈ W.desk.committed ∧ a ∈ W.desk.book.committed

variable {C C' key g Z} {b : Name} {s t r : X.State} {u u' u'' : Both' Z}
theorem Near.refl (b : Name) (s : X.State) : Near b s s := ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ h => h⟩
theorem Near.trans (h : Near b s t) (h' : Near b t r) : Near b s r :=
  ⟨fun b' n f => h'.fresh b' n (h.fresh b' n f), fun j y n => (h'.mark j y n).trans (h.mark j y n), fun j y n => (h'.took j y n).trans (h.took j y n),
    h'.answered.trans h.answered, fun n i => h'.budget n (h.budget n i)⟩
/-- A change of the vault and of fields that the frame does not read. -/
theorem Near.of_eq (h : t.2.1 = s.2.1) (h₁ : ∀ j b', b' ≠ b → t.1.stage j b' = s.1.stage j b') (h₂ : ∀ b' ≠ b, b' ∈ t.1.spoiled → b' ∈ s.1.spoiled)
    (h₃ : ∀ b' ≠ b, t.1.chosen b' = s.1.chosen b') (h₄ : ∀ b' ≠ b, ∀ a ∈ X.attempts b', ∀ j, (j, a) ∈ t.1.summed → (j, a) ∈ s.1.summed) : Near b s t :=
  ⟨fun b' n f => ⟨fun j => (h₁ j b' n).trans (f.stage j), fun m => f.spoiled (h₂ b' n m), (h₃ b' n).trans f.chosen, h ▸ f.made,
    fun a ha j m => f.summed a ha j (h₄ b' n a ha j m), h ▸ f.committed⟩, fun _ _ _ => by rw [h], fun _ _ _ => by rw [h], by rw [h], fun n i => by
      unfold Budget at *; rwa [h]⟩
theorem Inside.refl (b : Name) (u : Both' Z) : Inside Z b u u := ⟨.refl _ _, fun _ _ => rfl⟩
theorem Inside.trans (h : Inside Z b u u') (h' : Inside Z b u' u'') : Inside Z b u u'' := ⟨h.1.trans h'.1, fun b' n => (h'.2 b' n).trans (h.2 b' n)⟩
theorem Inside.apart (h : Inside Z b u u') : Apart Z b u u' := ⟨h.1.fresh, h.1.mark, h.1.took, h.1.answered, h.2⟩
theorem quiet_inside (h : Quiet g Z u u') (b : Name) : Inside Z b u u' :=
  ⟨.of_eq h.held (fun _ _ _ => by rw [h.front]) (fun _ _ => by rw [h.front]; exact id) (fun _ _ => by rw [h.front]) fun _ _ _ _ _ => by rw [h.front]; exact id,
    fun _ _ => by rw [h.roots]⟩
theorem told_inside (h : Told g Z u u') (b : Name) : Inside Z b u u' := by
  obtain ⟨t, -, h⟩ := h
  have e : Inside Z b u (u.1, { u.2.1 with told := t }, u.2.2) :=
    ⟨.of_eq rfl (fun _ _ _ => rfl) (fun _ _ => id) (fun _ _ => rfl) fun _ _ _ _ _ => id, fun _ _ => rfl⟩
  exact e.trans (quiet_inside h b)
theorem Same.refl (u : Both' Z) : Same Z u u := ⟨rfl, rfl⟩
theorem Same.trans (h : Same Z u u') (h' : Same Z u' u'') : Same Z u u'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem quiet_same (h : Quiet g Z u u') : Same Z u u' := ⟨by rw [h.front], h.roots⟩
theorem told_same (h : Told g Z u u') : Same Z u u' := by obtain ⟨t, -, h⟩ := h; exact ⟨by rw [h.front], h.roots⟩
theorem mem_attempts {a : Name} : a ∈ X.attempts b ↔ .attempt a ∈ X.items b := by
  simp only [Firm.attempts, List.mem_filterMap]
  exact ⟨fun ⟨y, h, e⟩ => by cases y <;> simp_all, fun h => ⟨_, h, rfl⟩⟩
theorem nodup_attempts {ε : ℝ} (ok : X.Ok ε) (b : Name) : (X.attempts b).Nodup := by
  refine (ok.items b).1.filterMap fun y y' a h h' => ?_
  cases y <;> cases y' <;> simp_all
theorem batch_attempt {ε : ℝ} (ok : X.Ok ε) {a : Name} : a ∈ X.attempts b ↔ X.batch (.attempt a) = b := mem_attempts.trans ((ok.items b).2 _)

/-! ## The steps -/
def Makes : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) u slot u', Firm.Set C key g Z u → Fresh b u.2 → Runs C C' Q key g Z (order (.make b)) u slot u' →
  Inside Z b u u' ∧ Unheld b u'.2 ∧ (∀ j, u'.2.1.stage j b = .fresh) ∧ (∀ y ∈ X.items b, y ∈ u'.1.fixed) ∧
    ∀ a ∈ X.attempts b, slot a = (u'.2.1.at' (some (.attempt a))).slot
def Locks : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) u a u', Firm.Set C key g Z u → Unheld b u.2 → (∀ j, u.2.1.stage j b = .fresh) →
  Runs C C' Q key g Z (order (.round (X.crew b) (.lock b))) u a u' → Inside Z b u u' ∧ Unheld b u'.2 ∧ u'.1.roots b = (a, u'.1.asked) ∧
    ∀ j ∈ X.crew b \ C, u'.2.1.stage j b = .locked ∧ ∃ r, a j = some r ∧ Rooted C' key g b j r u'.2
def Readies : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) u u', Firm.Set C key g Z u → Unheld b u.2 → (∀ j ∈ X.crew b \ C, u.2.1.stage j b = .locked) →
  Runs C C' Q key g Z (order (.notice (X.crew b) (.ready b))) u () u' → Inside Z b u u' ∧ Same Z u u' ∧ Readied C b u'.2
def Opens : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) (K : Finset Name) u a u', Firm.Set C key g Z u → Readied C b u.2 → K ⊆ (X.attempts b).toFinset →
  Budget b Q u.2 → Runs C C' Q key g Z (order (.round (X.crew b) (.opens b K))) u a u' → Inside Z b u u' ∧ Same Z u u' ∧ Passed C b K u'.2.1 ∧
    Others C b u'.2.2.1 ∧ (∀ x ∈ X.attempts b, x ∉ K → Waiting C b x u'.2.2.1) ∧ (∀ x ∈ X.attempts b, ∀ j, (j, x) ∉ u'.2.1.summed) ∧
    ∀ j ∈ X.crew b \ C, ∃ o, a j = some o ∧ ∀ x ∈ X.leaves b j,
      if x ∈ K then o.2 x = ((u'.2.1.formed j x).1, g.truth C' u'.2.1 u'.2.2.2 x j) else o.1 x = u'.2.1.formed j x
def Sums : Prop := Each fun _ X C C' Q key g Z => ∀ (b : Name) (K : Finset Name) (s : Salt) u a u', Passed C b K u.2.1 → K ⊆ (X.attempts b).toFinset →
  (∀ x ∈ X.attempts b, ∀ j, (j, x) ∉ u.2.1.summed) → Runs C C' Q key g Z (order (.round (X.crew b) (.sums K s))) u a u' →
  Inside Z b u u' ∧ Same Z u u' ∧ u'.2.2.1 = u.2.2.1 ∧ Passed C b K u'.2.1 ∧ ∀ j ∈ X.crew b \ C, ∃ y, a j = some y ∧ ∀ x ∈ K,
    Firm.Sent' u'.2 j (.inl (.sums x K s (y x))) ∧ True' C' key g u'.2 j (.inl (.sums x K s (y x)))
def Takes : Prop := Each fun _ X C C' Q key g Z => ∀ (b a : Name) (w) u u', Firm.Set C key g Z u → a ∈ X.attempts b → Waiting C b a u.2.2.1 →
  Runs C C' Q key g Z (order (.notice (X.crew b) (.take a w))) u () u' → Inside Z b u u' ∧ Same Z u u' ∧ u'.2.1 = u.2.1 ∧
    (∀ j ∈ X.crew b \ C, u'.2.2.1.desk.book.mark j (.attempt a) = some .free ∧ u'.2.2.1.desk.book.took j a = w) ∧
    (∀ j y, y ≠ .attempt a → u'.2.2.1.desk.book.mark j y = u.2.2.1.desk.book.mark j y) ∧
    (∀ j x, x ≠ a → u'.2.2.1.desk.book.took j x = u.2.2.1.desk.book.took j x) ∧
    u'.2.2.1.desk.committed = u.2.2.1.desk.committed ∧ u'.2.2.1.desk.book.committed = u.2.2.1.desk.book.committed

end RobustTables.Sound.Batch
