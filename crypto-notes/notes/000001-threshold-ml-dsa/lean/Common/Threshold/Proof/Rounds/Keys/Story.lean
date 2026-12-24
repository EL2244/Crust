import Common.Threshold.Statement.Rounds.Keys
/-! # The toy of keys: the story keeps the order -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {s : ℕ} {c c' : Committee (types F G N)} {m : ℕ}
/-- The key of the first session. -/
def first (l : History F G N) : G := (l.getLast?.bind (·.2.key)).elim 0 (·.1)
theorem first_cons (a) {l : History F G N} (h : l ≠ []) : first (a :: l) = first l := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [first, List.getLast?_cons_cons]
theorem story_at (l : History F G N) : story s c c' m l = match l.length with
    | 0 | 1 => .keygen c c.parties
    | 2 => .sign ⟨first l, c⟩ c.parties m
    | 3 => .reshare ⟨first l, c⟩ c.parties c' c'.parties
    | 4 => .adopt ⟨first l, c'⟩ c'.parties (Nat.pair s 3)
    | _ => .sign ⟨first l, c'⟩ c'.parties m := rfl
/-- What the history lists at each length. -/
theorem story_listed {l : History F G N} (h : Told (story s c c' m) l) :
    (1 ≤ l.length → l.length ≤ 3 → ∃ x, listed s l ⟨first l, c⟩ = some (x, c.parties)) ∧
    (4 ≤ l.length → listed s l ⟨first l, c'⟩ = some (Nat.pair s 3, c'.parties)) ∧
    ∀ q ∈ l, ∀ h P a Q, q.1 = .reshare h P a Q → h.com = c := by
  induction h with
  | nil => simp
  | @cons l v _ hv ih =>
    have e := story_at (s := s) (c := c) (c' := c') (m := m) l
    refine ⟨?_, ?_, fun q hq h P a Q hh => (List.mem_cons.1 hq).elim (fun r => ?_) fun r => ih.2.2 q r h P a Q hh⟩
    rotate_left 2
    · rw [r, e] at hh
      split at hh <;> cases hh
      rfl
    all_goals
      rcases hn : l.length with _ | _ | _ | _ | _ | n <;> rw [hn] at e ih <;> rw [e] at hv ⊢ <;> dsimp only at hv <;>
        simp only [List.length_cons, hn] <;> intros <;> try omega
    · obtain rfl := List.length_eq_zero_iff.1 hn
      obtain ⟨X, hX⟩ := hv
      exact ⟨Nat.pair s 0, by simp [listed, first, hX, Task.new]⟩
    · obtain ⟨X, hX⟩ := hv
      obtain ⟨x, hx⟩ := ih.1 (by omega) (by omega)
      rw [first_cons _ (by rintro rfl; cases hn)]
      by_cases q : first l = X
      · exact ⟨Nat.pair s l.length, by simp [listed, hX, Task.new, q]⟩
      · exact ⟨x, by simp [listed, hX, Task.new, Task.old, q, hx]⟩
    · replace hv : v.key = none := hv
      rw [first_cons _ (by rintro rfl; cases hn)]
      simpa only [listed, hv] using ih.1 (by omega) (by omega)
    · replace hv : v.key = some (first l, c'.parties) := hv
      rw [first_cons _ (by rintro rfl; cases hn)]
      simp [listed, hv, Task.new, hn]
    · replace hv : v.key = some (first l, c'.parties) := hv
      rw [first_cons _ (by rintro rfl; cases hn)]
      simp [listed, hv]
    · replace hv : v.key = none := hv
      rw [first_cons _ (by rintro rfl; cases hn)]
      simpa only [listed, hv] using ih.2.1 (by omega)
theorem storyInOrder : StoryInOrder := by
  intro F G _ _ _ N s C c c' m ne fit n hn l hl
  obtain ⟨a, b, d⟩ := story_listed hl
  have fc := fit c (by simp)
  have fc' := fit c' (by simp)
  have e := story_at (s := s) (c := c) (c' := c') (m := m) l
  constructor
  · rcases hl : l.length with _ | _ | _ | _ | _ | k <;> rw [hl] at e a b <;> rw [e] <;>
      simp only [InOrder, Task.new, Task.old, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff,
        implies_true, and_true, true_and]
    · exact fc
    · exact fc
    · obtain ⟨x, hx⟩ := a (by omega) (by omega)
      exact ⟨_, hx, subset_rfl, fc.1⟩
    · obtain ⟨x, hx⟩ := a (by omega) (by omega)
      exact ⟨fc', _, hx, subset_rfl, fc.1⟩
    · refine ⟨_, b (by omega), subset_rfl, fc'.1, fun h P y q => ?_⟩
      cases q
      exact ⟨rfl, fun q hq P' a Q r => ne (d q hq _ _ _ _ r).symm⟩
    · exact ⟨_, b (by omega), subset_rfl, fc'.1⟩
  · intro q
    rw [e, q]
    rcases hn with rfl | hn
    · exact ⟨_, _, rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨_, _, rfl⟩
end Common.Threshold.Rounds.Keys
