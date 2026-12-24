import Common.Threshold.Proof.Rounds.Keys.Serves
import Common.Threshold.Proof.Rounds.Keys.Story
/-! # The toy of keys: each kind of task gives a key that signs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {s : ℕ} {c c' : Committee (types F G N)} {m : ℕ}

theorem Announced.cons {P} {l : History F G N} {h} (x) : Announced P l h → Announced P (x :: l) h :=
  fun ⟨q, a, b⟩ => ⟨q, List.mem_cons_of_mem _ a, b⟩
theorem story_announced {l : History F G N} (h : Told (story s c c' m) l) :
    (1 ≤ l.length → Announced making l ⟨first l, c⟩) ∧ (4 ≤ l.length → Announced moving l ⟨first l, c'⟩) ∧
      (5 ≤ l.length → Announced adopting l ⟨first l, c'⟩) := by
  induction h with
  | nil => simp
  | @cons l v _ hv ih =>
    have e := story_at (s := s) (c := c) (c' := c') (m := m) l
    by_cases nil : l = []
    · subst nil
      obtain ⟨X, hX⟩ : ∃ X, v.key = some (X, c.parties) := hv
      refine ⟨fun _ => ⟨_, List.mem_cons_self, ⟨_, _, rfl⟩, c.parties, ?_, .inl ⟨_, rfl⟩⟩, by simp, by simp⟩
      simp [first, hX]
    rw [first_cons _ nil, List.length_cons]
    refine ⟨fun _ => (ih.1 (List.length_pos_iff.2 nil)).cons _, fun p => ?_, fun p => ?_⟩
    · by_cases q : l.length = 3
      · rw [q] at e
        rw [e] at hv ⊢
        exact ⟨_, List.mem_cons_self, ⟨_, _, _, _, rfl⟩, _, hv, .inl ⟨_, rfl⟩⟩
      · exact (ih.2.1 (by omega)).cons _
    · by_cases q : l.length = 4
      · rw [q] at e
        rw [e] at hv ⊢
        exact ⟨_, List.mem_cons_self, ⟨_, _, _, rfl⟩, _, hv, .inr ⟨_, _, rfl⟩⟩
      · exact (ih.2.2 (by omega)).cons _
theorem storyServedAfter : StoryServedAfter := by
  intro F G _ _ _ N Φ mobile s C c c' m ne fit K M B
  have one {n win} (h : ∀ g, K.adv B M (.fixed g) C n win = 1) : FixedAndRandom fun E => K.adv B M E C n win = 1 :=
    (fixedAndRandom_ge _ (ε := 0) fun g => by rw [sub_zero]; exact (h g).ge).imp fun E h =>
      le_antisymm (Env.pr_le_one _ _) ((sub_zero (1 : ℝ)).ge.trans h)
  refine ⟨one fun g => serves_after facts (storyInOrder F G N s C c c' m ne fit 2 (.inl rfl)) fun l told len x hx => ?_,
    fun n kind hk => one fun g => serves_after facts (storyInOrder F G N s C c c' m ne fit (n + 5) (.inr (by omega)))
      fun l told len x hx => ?_⟩ <;> rw [story_at, len] at hx <;> cases hx
  · exact (story_announced told).1 (by omega)
  · rcases List.mem_pair.1 hk with rfl | rfl
    exacts [(story_announced told).2.1 (by omega), (story_announced told).2.2 (by omega)]
end Common.Threshold.Rounds.Keys
