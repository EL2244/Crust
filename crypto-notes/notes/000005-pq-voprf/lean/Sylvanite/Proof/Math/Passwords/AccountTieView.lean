import Sylvanite.Proof.Math.Passwords.AccountTieOne
/-! What a class shows of the notes that an admitted step reads. -/
namespace Sylvanite.Pw.Account
open Final Harden Web

variable {b : Book} {m : Mode}

theorem recent_iff (o : b.log.Pairwise fun e e' => e'.1 ≤ e.1) {e} (h : m.since ≤ e.1) : e ∈ (b.shows m).recent ↔ e ∈ b.log := by
  refine ⟨fun x => (List.takeWhile_sublist _).subset x, ?_⟩
  simp only [Book.shows]
  generalize b.log = l at o
  induction l with
  | nil => nofun
  | cons x l ih =>
    intro y
    have : m.since ≤ x.1 := by
      rcases List.mem_cons.1 y with rfl | y
      exacts [h, h.trans (List.rel_of_pairwise_cons o y)]
    rw [List.takeWhile_cons_of_pos (by simpa using this)]
    exact (List.mem_cons.1 y).elim (· ▸ .head _) fun y => .tail _ (ih o.of_cons y)

theorem shows_era (h : m.since = 0 ∨ (b.shows m).notes.era ≠ some 0) : (b.shows m).notes.era = b.notes.era := by
  simp only [Book.shows, Notes.blur] at h ⊢
  rcases e : b.notes.era with _ | g <;> simp_all <;> omega

theorem shows_none : (b.shows m).notes.record = none ↔ b.notes.record = none := by simp [Book.shows, Notes.blur]

theorem shows_new (h : m.since = 0 ∨ ((b.shows m).notes.record.elim (b.shows m).notes.unknown fun x => some (min x.1 x.2)) ≠ some 0) :
    (b.shows m).notes.record = b.notes.record ∧ (b.notes.record = none → (b.shows m).notes.unknown = b.notes.unknown) ∧
      ∀ v g, b.notes.record = some (v, g) → m.since ≤ g := by
  simp only [Book.shows, Notes.blur] at h ⊢
  rcases e : b.notes.record with _ | ⟨v, g⟩
  · rcases e' : b.notes.unknown with _ | u <;> simp_all <;> omega
  · simp only [e, Option.map_some, Prod.map, Option.elim_some, ne_eq, Option.some.injEq, Prod.mk.injEq] at h ⊢
    refine ⟨?_, nofun, ?_⟩
    · split_ifs at h ⊢ <;> omega
    · rintro _ _ ⟨rfl, rfl⟩; split_ifs at h <;> omega

theorem shows_size {r} (h : r ∈ m.quiet ∨ r ∈ m.tried ∨ r ∈ m.set) : (b.shows m).size r = (b.read r).map fun x => decide (x.length < 2 ^ 20) := by
  simp only [Book.shows]; rw [if_pos (by simpa [or_assoc] using h)]

theorem shows_base {g β} (h : m.since ≤ g) (e : b.notes.bases.lookup g = some β) (two : 2 ≤ β ∧ ∀ x ∈ b.notes.record, 2 ≤ x.1) :
    (b.shows m).notes.record.map (·.1) = (b.shows m).notes.bases.lookup g ↔ b.notes.record.map (·.1) = some β := by
  have (f : ℕ → ℕ) : ((b.notes.bases.filter (m.since ≤ ·.1)).map (Prod.map id f)).lookup g = some (f β) := by
    generalize b.notes.bases = l at e
    induction l with
    | nil => cases e
    | cons x l ih =>
      obtain ⟨x, y⟩ := x
      by_cases c : g = x
      · subst c; simp at e; simp [h, e]
      · rw [List.lookup_cons, beq_eq_false_iff_ne.2 c] at e
        rw [List.filter_cons]; split
        · simpa [List.lookup_cons, beq_eq_false_iff_ne.2 c] using ih e
        · exact ih e
  simp only [Book.shows, Notes.blur, this]
  rcases e : b.notes.record with _ | ⟨v, _⟩
  · simp
  · have := two.2 _ e
    simp only [Option.map_some, Prod.map, Option.some.injEq] at this ⊢
    grind

theorem shows_moved (x : b.notes.next ≠ none) (h : m.since = 0 ∨ 2 ≤ (b.shows m).notes.base) :
    (b.shows m).notes.base = b.notes.base := by
  simp only [Book.shows, Notes.blur, x, if_false] at h ⊢
  split_ifs at h ⊢ <;> omega

theorem shows_still {v} (h : m.since ≤ v) (two : 2 ≤ v) :
    (b.shows m).notes.record.map (·.1) = some v ↔ b.notes.record.map (·.1) = some v := by
  simp only [Book.shows, Notes.blur]
  rcases b.notes.record with _ | ⟨u, _⟩
  · simp
  · simp only [Option.map_some, Prod.map, Option.some.injEq]; split_ifs <;> omega

theorem put_eq {u : List (ℕ × Entry)} (h : ∀ e ∈ u, m.fits (m.offered (b.shows m).recent b.notes.next) e) :
    abstract.put m u b = { b with log := u ++ b.log } := if_pos h

end Sylvanite.Pw.Account
