import Common.Threshold.Proof.Rounds.RecordsTools
/-! # Proofs for the records that the goals in rounds decide -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
noncomputable section
namespace Common.Threshold.Rounds.Records
open Classical Finset Function Common Witness Sessions

attribute [local simp] Won Lost terms poll kept stuck forged barred all signing signed make made making Untrue held Sessions.ask Log.Clean Log.Corrupt party
  started_step started_corrupt started_nil noted_step noted_corrupt noted_nil ret_bind pure_bind' leaves_pure leaves_ret' Model.Fitting Model.Fit
  Model.Honest Log.Born protects_iff' bears' fixedly' filter_insert filter_singleton insert_subset_iff exists_held forall_held Coordinator.goal Coordinator.done
  Coordinator.failed Coordinator.stalled Coordinator.hung Coordinator.framed Coordinator.unexplained Coordinator.misled Coordinator.refused
  Coordinator.unproved Coordinator.served Coordinator.Stands Coordinator.Ready Coordinator.Able Coordinator.Late Coordinator.Excused Coordinator.Whole
  Coordinator.Due Coordinator.Fits Task.Names Task.Has Task.old Task.new Task.parties Task.Covers Record.Missed Record.frames Record.Had Record.Made Record.Took
  Frame.Kept Holds Got Authentic Impartial deaf movedAway or_imp forall_and

theorem s0 (P) : (Task.sign (held 0) P 7).Safe plain ⟨(), []⟩ := safe (by simp) (by simp)
theorem s3 (P) : (Task.sign (held 0) P 7).Safe plain ⟨(), [.corrupt 3]⟩ := safe (by simp) (by simp)
theorem forged_counts : Forged := by
  have := s0 all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
theorem forgiven : Forgiven := by
  have := s3 all
  refine ⟨?_, ?_⟩ <;> simp_all
theorem slow : Slow := by
  have : (Task.sign (held 0) all 7).Safe plain ⟨(), [.step 1 0 poll () [], .corrupt 3]⟩ := safe (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩ <;> simp_all
theorem later : Later := by
  have := s3 all
  simp only [Later, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
theorem served : Served := by
  have := s3 all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
  exact fun _ => by decide
theorem moved : Moved := by
  refine ⟨?_, ?_, ?_⟩ <;> simp
theorem fitting : Fitting := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
theorem own_need : OwnNeed := fun need hn a ha keep ε h => by
  have := (h.1.2 (held 0).com (.inl ⟨0, .inl rfl⟩) (by simp) (by simp)).2 a (List.mem_singleton_self a)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ha
  rcases hn with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Aim.needs] at this
end Common.Threshold.Rounds.Records
