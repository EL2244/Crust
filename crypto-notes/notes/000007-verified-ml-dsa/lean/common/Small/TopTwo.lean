import Small.GlueRun
/-! Both targets meet what the proofs need. -/
open MlDsa MlDsa.Processor
namespace Small

theorem X64.decode_len {w n : Nat} {m : Mop} (h : X64.decode w = some (m, n)) : 0 < n ∧ n ≤ 15 := by
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next k => obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact k
  · cases h

theorem Two.ok {T : Target} (h : Two T) : T.Ok := by
  rcases h with rfl | rfl
  · exact ⟨by decide, fun w m n e => ⟨(X64.decode_len e).1, (X64.decode_len e).2, .inl rfl⟩⟩
  · refine ⟨by decide, fun w m n e => ?_⟩
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨by decide, Nat.le_refl 4, .inr rfl⟩

end Small
