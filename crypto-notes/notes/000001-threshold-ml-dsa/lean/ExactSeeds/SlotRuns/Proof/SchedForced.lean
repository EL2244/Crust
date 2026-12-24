import ExactSeeds.SlotRuns.Proof.SchedOnce
/-! The rounds that hold a Verdict. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

/-- A round of Verdict holds no place. -/
theorem verdict_empty (s : u.step X.t = .verdict k a g) : ¬ u.Holds X.t a' z := fun q => by
  have n {b i} : u.clock X.t ≠ some (b, i) := fun t => by simpa [s] using clock_iff.1 t
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · simpa [s] using q.1
  · simpa [s] using q.2
  · simpa [s] using (holds_fetch.1 q).2
  · simpa [s] using q.2.2
  · simp [Sight.Holds, s] at q
  · simp [Sight.Holds, s] at q
  · simp [Sight.Holds, s] at q
  · obtain ⟨-, i, t, -⟩ := level_iff.1 q.1; exact n t
  · exact n q.2.1
/-- The round of the last Mark in the short schedule holds marks of the first attempt only. -/
theorem early_marks (s : u.step X.t = .mark true) (b : X.Γ.short u.req = true) (q : u.Holds X.t a z) :
    a = 0 ∧ ∃ x, z = .plain .two (.mark x) := by
  have f : X.Γ.fast = true ∧ u.one = true := by simpa [short_eq] using b
  have n {b i} : u.clock X.t ≠ some (b, i) := fun t => by simpa [s, f.1] using clock_iff.1 t
  have l := (holds_lt q).1
  rw [short_length b] at l
  refine ⟨by omega, ?_⟩
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · simpa [s] using q.1
  · exact ⟨_, rfl⟩
  · simpa [s, f.2] using (holds_fetch.1 q).2
  · simpa [s] using q.2.2
  · simp [Sight.Holds, s] at q
  · simp [Sight.Holds, s] at q
  · simp [Sight.Holds, s] at q
  · obtain ⟨-, i, t, -⟩ := level_iff.1 q.1; exact (n t).elim
  · exact (n q.2.1).elim
theorem forced (q : u.check X.t ≠ none) (t : X.Takes u e y) (n : (X.next u e y).step X.t ≠ .stop) : e = 0 := by
  obtain ⟨⟨k, a⟩, q⟩ := Option.ne_none_iff_exists'.1 q
  funext i z
  have part : e i z = e.on i z := by simp [Msg.on]
  change e i z = 0
  rw [part]
  by_cases m : u.Holds X.t i z
  swap
  · exact on_zero t m
  rcases check_iff.1 q with ⟨g, s⟩ | ⟨s, b, -⟩
  · exact (verdict_empty s m).elim
  obtain ⟨i0, x, rfl⟩ := early_marks s b m
  have E : u.Ends X.t := by unfold Sight.Ends; rw [s]; trivial
  obtain ⟨w1, s1, φ, s2, hv, -⟩ := step_mark_true.1 s
  obtain ⟨φ', sd, hφ⟩ : ∃ φ', u.said X.t e = .marks φ' ∧ φ' 0 x.1 x.2 = e.on 0 (.plain .two (.mark x)) := by
    unfold Sight.said
    rw [s]
    exact ⟨_, rfl, by simp⟩
  by_contra c
  have none : unmarked u.req [φ, φ'] = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj => by
    have := mem_unmarked.1 hj
    have l := this.1
    rw [short_length b] at l
    obtain rfl : j = 0 := by omega
    rw [i0, ← hφ, this.2 φ' (by simp)] at c
    exact c rfl
  have st : stepOn (X.next u e y) (u.view ++ [u.said X.t e]) = .stop := by
    rw [hv, sd]
    change tail _ _ _ _ _ (unmarked u.req [φ, φ']) 0 [] = _
    rw [none]; rfl
  apply n
  rw [← stepOn_self, moves E, st]
  simpa [skipOf] using st
theorem after_check (h : X.Grown u) (p : X.Follows u v) (q : (∃ a g, v.step X.t = .low a g) ∨ (∃ a g D, v.step X.t = .band a g D) ∨
    ∃ a, v.step X.t = .release a) : u.check X.t ≠ none := by
  have last : v.view.getLast? = some .pass := by
    rcases q with ⟨a, g, s⟩ | ⟨a, g, D, s⟩ | ⟨a, s⟩
    · obtain ⟨w, e, -⟩ := step_low s; rw [e]; simp
    · obtain ⟨w, V, w1, e, -⟩ := step_band s; rw [e]; simp
    · obtain ⟨w, V, w1, g, -, -, -, -, ⟨e, -⟩ | ⟨m, e, -⟩⟩ := step_release s <;> rw [e] <;> simp
  have so := step_on h (.single p)
  obtain ⟨e, y, t, rfl⟩ := p
  by_cases n : u.Ends X.t
  · rw [moves n] at last
    rcases skip_cases (Γ := X.Γ) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ | ⟨j, a, g, s⟩
    · have : u.said X.t e = .pass := by simpa [j] using last
      unfold Sight.said at this
      unfold Sight.check
      generalize u.step X.t = s at this
      cases s <;> simp at this ⊢
    · simp [j] at last
    · have b := step_early_short s
      have m := (step_tail (a := a) (g := g) (by rw [show step _ _ _ _ = _ from s]; rfl)).mark
        (e := fun a => scale ((X.next u e y).seen a).c (low X.t))
      have l : u.view.length = 4 := by simpa using b.2
      rw [List.take_left' l] at m
      rw [check_iff.2 (.inr ⟨so.trans m, b.1, rfl, rfl⟩)]
      simp
  · rw [(stays h t n).2] at q
    unfold Sight.Ends at n
    rcases q with ⟨a, g, s⟩ | ⟨a, g, D, s⟩ | ⟨a, s⟩ <;> rw [s] at n <;> exact (n trivial).elim
end ExactSeeds.SlotRuns.Proof.Sched
