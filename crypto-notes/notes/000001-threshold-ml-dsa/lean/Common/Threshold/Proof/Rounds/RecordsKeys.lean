import Common.Threshold.Proof.Rounds.RecordsTools
/-! # Proofs for keys, moves and acts -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
noncomputable section
namespace Common.Threshold.Rounds.Records
open Classical Finset Function Common Witness Sessions

attribute [local simp] Won Lost terms poll kept stuck forged barred all signing signed make made making Untrue held Sessions.ask Log.Clean Log.Corrupt party
  started_step started_corrupt started_nil noted_step noted_corrupt noted_nil ret_bind pure_bind' leaves_pure leaves_ret' Model.Fitting Model.Fit
  Model.Honest Log.Born protects_iff' bears' fixedly' filter_insert filter_singleton insert_subset_iff Coordinator.goal Coordinator.done
  Coordinator.failed Coordinator.stalled Coordinator.hung Coordinator.framed Coordinator.unexplained Coordinator.misled Coordinator.refused
  Coordinator.unproved Coordinator.served Coordinator.Stands Coordinator.Ready Coordinator.Able Coordinator.Late Coordinator.Excused Coordinator.Whole
  Coordinator.Due Coordinator.Fits Task.Names Task.Has Task.old Task.new Task.parties Task.Covers Record.Missed Record.frames Record.Had Record.Made Record.Took
  Frame.Kept Holds Got Authentic Impartial deaf movedAway or_imp forall_and

theorem made_safe (run n m) : (Task.keygen (held 5).com all).Safe plain ⟨(), made [1, 2] run n ++ made [3] run m⟩ := safe (by simp) (by simp)
theorem listed : Won (terms.misled plain fun _ => 0)
    [⟨.keygen (held 5).com {1, 2}, [[kept 1 0 make [.key 5], kept 2 0 make [.key 5]]], { key := some (5, all) }⟩] (made [1, 2]) := by
  have a : (Task.keygen (held 5).com {1, 2}).Safe plain ⟨(), made [1, 2]⟩ := safe (by simp) (by simp)
  simp only [Won, Lost, Coordinator.failed, Coordinator.misled, Coordinator.goal, Coordinator.done, making, pure_bind', leaves_pure, Option.mem_def,
    Option.some.injEq, exists_eq_left', id]
  rw [ex_one rfl (.inl ⟨_, rfl⟩)]; simp at a ⊢; simp [*]
theorem whole : Whole := by
  have a := made_safe
  have b : (Task.reshare (held 5) all (held 5).com all).Safe plain ⟨(), made [1, 2, 3]⟩ := safe (by simp) (by simp)
  have c : ∀ c ∈ all, Holds ⟨(), made [1, 2, 3]⟩ [making [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make [.key 5]]]] (held 5) c :=
    fun c hc => .inl ⟨all, by simp, hc⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, listed⟩ <;>
  simp only [Won, Lost, Coordinator.failed, Coordinator.misled, Coordinator.goal, Coordinator.done, making, pure_bind', leaves_pure, Option.mem_def,
    Option.some.injEq, exists_eq_left', id] <;>
    (first | rw [ex_two rfl (.inl ⟨_, rfl⟩)] | rw [ex_one rfl (.inl ⟨_, rfl⟩)]) <;> simp [-Holds] at a b c ⊢ <;> simp [*, -Holds]
theorem after : After := by
  have a : ∀ k ∈ [0, 5], (Task.sign (held k) all 7).Safe plain ⟨(), made [1, 2, 3]⟩ := by
    simp only [List.forall_mem_cons]; exact ⟨safe (by simp) (by simp), safe (by simp) (by simp), nofun⟩
  have m : (making [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make [.key 5]]]).Made ⟨(), made [1, 2, 3]⟩ (held 5) all := by simp
  have c : ∀ c ∈ all, Holds ⟨(), made [1, 2, 3]⟩ [making [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make [.key 5]]]] (held 5) c :=
    fun c hc => .inl ⟨all, m, hc⟩
  have d : ∀ c, Holds ⟨(), made [1, 2, 3]⟩ [making [[kept 1 0 make [.key 5], kept 2 0 make [.key 5], kept 3 0 make [.key 5]]]] (held 0) c :=
    fun c => .inr ⟨fun h D q => by obtain ⟨rfl, -⟩ := made_eq rfl (.inl ⟨_, rfl⟩) q; simp, .inl rfl⟩
  refine ⟨leaves_map _ _ (leaves_mono _ (P := id) ?_ fun _ h => ⟨h, _, rfl, _, rfl, _, List.mem_singleton_self _, rfl, _, m⟩), ?_,
    leaves_map _ _ (leaves_all _ ?_)⟩
  · simp [-Holds] at a c ⊢; simp [*, -Holds]
  · simp [-Holds] at a d ⊢; simp [*, -Holds]
  · rintro _ ⟨-, _, ⟨⟩, _, ⟨⟩, _, hq, -, _, q⟩
    obtain rfl := List.mem_singleton.1 hq
    simpa using (made_eq rfl (.inl ⟨_, rfl⟩) q).1
theorem timely : let w := made [1, 2, 3] 10 [.key 5, .token 4]
    let e : Event parrot := .step 1 0 (.inl (.other none)) () []; let q : Record parrot := ⟨.adopt (held 5) all 4, [[kept 1 0 (.inl (.other none))]], {}⟩
    Won (terms.failed plain {}) [q] (e :: w) ∧ Lost (terms.failed plain {}) [q] (w ++ [e]) := by
  intro w e q
  have a : (Task.adopt (held 5) all 4).Safe plain ⟨(), e :: w⟩ := safe (by simp [e, w]) (by simp [e, w])
  have t : ∀ c ∈ all, q.Took ⟨(), e :: w⟩ (held 5) c := fun c h =>
    ⟨c, rfl, 10, .keygen (held 5).com none, ⟨none, .inl rfl⟩, by simpa [e, w] using h, by simpa [e, w] using h, by simpa [e, w] using h⟩
  have n : ¬ q.Took ⟨(), [e]⟩ (held 5) 1 := by rintro ⟨i, rfl, run, y, -, -, h, -⟩; simp [e] at h
  constructor
  · simp [e, w, q, -Record.Took] at a t ⊢; simp [a, t, first_cons, first_nil, -Record.Took]
  · refine leaves_bind _ _ (leaves_all _ fun _ h => n ?_)
    exact ((h.2.2.2.2.1 1 (by simp [q])).1.2.1 (held 5, all) rfl (by simp)).2.1 _ List.mem_cons_self rfl rfl _
      (by simp [e, w, first_cons, first_nil])
theorem adopted : Adopted := by
  have a : ∀ x, (Task.adopt (held 5) all x).Safe plain ⟨(), made [1, 2, 3] 10 [.key 5, .token 4]⟩ := fun _ => safe (by simp) (by simp)
  have a' : (Task.adopt (held 5) all 4).Safe plain ⟨(), made [1, 2] 10 [.key 5, .token 4]⟩ := safe (by simp) (by simp)
  have t : ∀ x v c, Record.Took ⟨(), made [1, 2, 3] 10 [.key 5, .token 4]⟩ ⟨.adopt (held 5) all x, [], v⟩ (held 5) c ↔ x = 4 ∧ (c = 1 ∨ c = 2 ∨ c = 3) :=
    fun x v c => ⟨by rintro ⟨i, rfl, run, y, -, -, -, q⟩; simp at q; tauto, by
      rintro ⟨rfl, h⟩; exact ⟨c, rfl, 10, .keygen (held 5).com none, ⟨none, .inl rfl⟩, by simpa using h, by simpa using h, by simpa using h⟩⟩
  have t' : ∀ v c, Record.Took ⟨(), made [1, 2] 10 [.key 5, .token 4]⟩ ⟨.adopt (held 5) all 4, [], v⟩ (held 5) c ↔ c = 1 ∨ c = 2 :=
    fun v c => ⟨by rintro ⟨i, rfl, run, y, -, -, q, -⟩; simp at q; tauto, fun h =>
      ⟨c, rfl, 10, .keygen (held 5).com none, ⟨none, .inl rfl⟩, by simpa using h, by simpa using h, by simpa using h⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, timely⟩ <;>
  simp only [Won, Lost, Coordinator.failed, Coordinator.misled, Coordinator.goal, Coordinator.done, making, pure_bind', leaves_pure, Option.mem_def,
    Option.some.injEq, exists_eq_left', id]
  · rw [ex_two rfl (.inr ⟨_, _, rfl⟩)]; simp [-Record.Took] at t; simp [t, -Record.Took]
  · simp [-Record.Took] at a t; simp [a, t, -Record.Took]
  · rw [ex_one rfl (.inr ⟨_, _, rfl⟩)]; simp [-Record.Took] at a t; simp [a, t, -Record.Took]
  all_goals rw [ex_one rfl (.inr ⟨_, _, rfl⟩)]; simp [-Record.Took] at a' t'; simp +contextual [a', t', -Record.Took]
theorem powers : Powers := by
  intro τ O RO S K s pub past u
  refine ⟨fun x h => ?_, fun i run x e => ⟨fun o => ⟨fun y => update u (S.card pub i) (some ((run, x), some y)), ?_, fun y => update_self ..⟩,
    fun o => ⟨fun c => ?_, fun n c f hf a b => ?_⟩⟩⟩
  · cases x with
    | step i run y => exact absurd rfl (h i run y)
    | _ => rfl
  · rw [Coordinator.guard, if_pos ⟨e, o⟩]
  · rw [Coordinator.guard, if_neg (by simp [o]), if_neg]
    rintro (q | ⟨-, q, -⟩)
    · exact q e
    · cases x <;> simp at c q
  · rw [Coordinator.guard, if_neg (by simp [o]), if_pos (.inr ⟨n, c, f, hf, a, b⟩)]
theorem unanswered : Unanswered := fun _ _ _ _ _ =>
  ⟨fun _ _ _ _ _ _ bad bad' y h => by rw [Coordinator.host, if_neg fun q => h (q bad bad' y)],
    fun _ _ _ _ _ h B C n => ⟨h.2 B C n _ (by simp only [List.mem_cons, true_or]), h.2 B C n _ (by simp only [List.mem_cons, true_or, or_true]),
      fun need k J x hx ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.2 B C n _ (.tail _ (.tail _ (List.mem_map.2 ⟨_, ha, rfl⟩)))⟩⟩
end Common.Threshold.Rounds.Records
