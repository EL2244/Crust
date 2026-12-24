import Glaze.SetCounts.Proof.Rules
/-! # Runs of one or two honest members, and five rules dropped -/
set_option linter.unusedSimpArgs false
namespace SetCounts.Rules
open Glaze.Game.Joined.Counted Function
open JointTest (Chal)

/-- One pool for the set, two lanes, `U = 12,500` and one pick, with one or two honest members, in the early form at size and cap zero. -/
def one (c : Chal) : World Unit Unit := ⟨fun _ => .univ, fun _ => (), fun _ _ _ => c, (49, 4476, 556), 1, 2, 12500, true, 0, 0, true, true⟩
def two (c : Chal) : World Bool Unit := ⟨fun _ => .univ, fun _ => (), fun _ _ _ => c, (49, 4476, 556), 1, 2, 12500, true, 0, 0, true, true⟩
theorem roomy : ∃ c, Admissible 49 4476 c ∧ ∀ z, charge c z ≤ 819200000 := by
  obtain ⟨c, fit⟩ := (overflows (49, 4476, 556) (by simp [formats])).1
  refine ⟨c, fit, fun z => ?_⟩
  have ch := charges (49, 4476, 556) (by simp [formats]) c fit
  have a := (ch.1 z).2; have b := (ch.2.1 (z.castLE (by norm_num))).2
  exact_mod_cast (show (charge c z : ℝ) ≤ 819200000 by norm_num at a b ⊢; linarith)
theorem runs : Runs := by
  obtain ⟨c, fit, room⟩ := roomy
  refine ⟨c, fit, ?_, fun x hx => ?_⟩
  · refine ⟨_, ((((((((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.reveal _ false 0 ?_ ?_ ?_)).tail (.reveal _ true 0 ?_ ?_ ?_)).tail (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail
      (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.score _ false (0, 0) ?_)).tail (.score _ true (0, 0) ?_)).tail
      (.answer _ false (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail (.answer _ true (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail (.bind _ false (0, 1) 0 ?_ ?_ ?_)).tail
      (.bind _ true (0, 1) 0 ?_ ?_ ?_)), ?_, ?_, ?_⟩ <;>
    simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed, room]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨_, ((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ false (0, 2) 0 ?_ ?_ ?_)).tail
      (.bind _ true (0, 2) 0 ?_ ?_ ?_)), ?_, ?_⟩ <;>
      simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed, room]
    · refine ⟨_, ((((((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.bind _ false (0, 2) 0 ?_ ?_ ?_)).tail (.score _ false (0, 2) ?_)).tail (.answer _ false (0, 2) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail
      (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.score _ true (0, 0) ?_)).tail
      (.answer _ true (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail (.bind _ true (0, 2) 0 ?_ ?_ ?_)), ?_, ?_⟩ <;>
      simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed, room]
/-- **More runs under both rules.** A lane serves twice, a complete block is dropped while the next block of its lane waits, and two answers split. -/
theorem live : ∃ c, Admissible 49 4476 c ∧ (∃ σ, Later (two c) start σ ∧ Released (two c) σ (0, 0) 0 0 ∧ Waits (two c) σ (0, 2)) ∧
    (∃ σ, Later (two c) start σ ∧ Complete (two c) σ (0, 0) ∧ σ.dropped false (0, 0) ∧ Waits (two c) σ (0, 2)) ∧
    ∃ σ, Later (two c) start σ ∧ Complete (two c) σ (0, 0) ∧ σ.answer false (0, 0) = some 0 ∧ σ.answer true (0, 0) = some 1 := by
  obtain ⟨c, fit, room⟩ := roomy
  refine ⟨c, fit, ⟨_, ((((((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.score _ false (0, 0) ?_)).tail
      (.score _ true (0, 0) ?_)).tail (.answer _ false (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail (.answer _ true (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail
      (.bind _ false (0, 2) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 2) 0 ?_ ?_ ?_)), ?_, ?_⟩,
    ⟨_, ((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ false (0, 2) 0 ?_ ?_ ?_)).tail
      (.bind _ true (0, 2) 0 ?_ ?_ ?_)), ?_, ?_, ?_⟩,
    _, ((((((((Relation.ReflTransGen.refl.tail (.mark _ false 0 ?_ ?_ ?_)).tail (.mark _ true 0 ?_ ?_ ?_)).tail
      (.bind _ false (0, 0) 0 ?_ ?_ ?_)).tail (.bind _ true (0, 0) 0 ?_ ?_ ?_)).tail (.score _ false (0, 0) ?_)).tail
      (.score _ true (0, 0) ?_)).tail (.answer _ false (0, 0) 0 0 ?_ ?_ ?_ ?_ fit ?_)).tail (.answer _ true (0, 0) 0 1 ?_ ?_ ?_ ?_ fit ?_)), ?_, ?_, ?_⟩ <;>
  simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed, room]

/-- **Control on the clause on lists.** In the late form each number of pools of one set has a complete list at `n_P = 1`. -/
theorem late (c) (N : ℕ) : ∃ σ, Later { one c with early := false } start σ ∧ ∀ n < N, Listed { one c with early := false } σ n := by
  induction N with
  | zero => exact ⟨_, .refl, by simp⟩
  | succ N ih =>
    obtain ⟨σ, r, l⟩ := ih
    refine ⟨_, r.tail (.reveal _ () N (by simp [one]) (by simp) (by simp [one])), fun n hn i hi => ?_⟩
    by_cases e : n = N
    exacts [.inr ⟨rfl, e⟩, .inl (l n (by omega) i hi)]

variable {P S : Type} (w : World P S) (σ σ' : State P S)
/-- The steps with one more: a count of marks falls to zero, a ledger falls to zero, or an answer passes a drop. -/
def Rollback : Prop := Step w σ σ' ∨ ∃ i s, σ' = { σ with marks := put σ.marks i s 0 }
def Reset : Prop := Step w σ σ' ∨ ∃ i n, σ' = { σ with ledger := put σ.ledger i n 0 }
def InFlight : Prop := Step w σ σ' ∨ ∃ i b k, σ.sent i b ∧ σ.answer i b = none ∧ σ' = { σ with answer := put σ.answer i b (some k) }
/-- **Control on (a).** If marks roll back, two pools of one set have a complete block at `n_P = 1`. -/
theorem rollback (c) : ∃ σ, Relation.ReflTransGen (Rollback (one c)) start σ ∧ Complete (one c) σ (0, 0) ∧ Complete (one c) σ (1, 0) := by
  refine ⟨_, ((((Relation.ReflTransGen.refl.tail (.inl (.mark _ () 0 ?_ ?_ ?_))).tail (.inl (.bind _ () (0, 0) 0 ?_ ?_ ?_))).tail (.inr ⟨(), (), rfl⟩)).tail
    (.inl (.mark _ () 1 ?_ ?_ ?_))).tail (.inl (.bind _ () (1, 0) 0 ?_ ?_ ?_)), ?_, ?_⟩ <;> simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed]
/-- **Control on (b).** If a ledger falls to zero while its pool lives, each number of releases is reached in one pool, where (b) allows 255. -/
theorem reset : ∃ c, Admissible 49 4476 c ∧ ∀ N : ℕ, ∃ σ, Relation.ReflTransGen (Reset (one c)) start σ ∧ ∀ j < N, Released (one c) σ (0, j) 0 0 := by
  obtain ⟨c, fit, room⟩ := roomy
  refine ⟨c, fit, fun N => ?_⟩
  let w := one c
  suffices h : ∃ σ, Relation.ReflTransGen (Reset w) start σ ∧ σ.marked () 0 ∧ (∀ j < N, σ.content () (0, j) = some 0 ∧ σ.answer () (0, j) = some 0) ∧
      ∀ j ≥ N, σ.content () (0, j) = none ∧ σ.answer () (0, j) = none ∧ ¬ σ.dropped () (0, j) by
    obtain ⟨σ, r, -, a, -⟩ := h
    exact ⟨σ, r, fun j hj _ _ => a j hj⟩
  induction N with
  | zero => refine ⟨_, Relation.ReflTransGen.refl.tail (.inl (.mark _ () 0 ?_ ?_ ?_)), ?_, ?_, ?_⟩ <;> simp [w, one, start, plus]
  | succ N ih =>
    obtain ⟨σ, r, m, a, f⟩ := ih
    obtain ⟨f1, f2, f3⟩ := f N le_rfl
    refine ⟨_, (((r.tail (.inr ⟨(), 0, rfl⟩)).tail (.inl (.bind _ () (0, N) 0 ?_ ?_ ?_))).tail (.inl (.score _ () (0, N) ?_))).tail (.inl (.answer _ () (0, N) 0 0 ?_ ?_ ?_ ?_ fit ?_)), ?_, fun j hj => ?_, fun j hj => ?_⟩
    all_goals first
      | (simp [w, one, put_apply, plus, State.Pending, World.members, m, f1, f2, f3, room]; done)
      | skip
    · by_cases e : j = N
      · simp [put_apply, e]
      · simpa [put_apply, e] using a j (by omega)
    · have e : j ≠ N := by omega
      obtain ⟨g1, g2, g3⟩ := f j (by omega)
      simp [put_apply, e, g1, g2, g3, State.Pending]

/-- **Control on (d).** If an answer in flight passes a drop, a complete block that does not wait is released later. -/
theorem inFlight (c) : ∃ σ σ', Later (one c) start σ ∧ InFlight (one c) σ σ' ∧ Complete (one c) σ (0, 0) ∧ ¬ Waits (one c) σ (0, 0) ∧ ¬ Released (one c) σ (0, 0) 0 0 ∧ Released (one c) σ' (0, 0) 0 0 := by
  refine ⟨_, _, (((Relation.ReflTransGen.refl.tail (.mark _ () 0 ?_ ?_ ?_)).tail (.bind _ () (0, 0) 0 ?_ ?_ ?_)).tail (.score _ () (0, 0) ?_)).tail (.drop _ () (0, 0) ?_),
    .inr ⟨(), (0, 0), 0, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> simp [two, one, start, put_apply, plus, State.Pending, State.charged, World.members, World.Lane, Released, Waits, Complete, Listed]
end SetCounts.Rules
