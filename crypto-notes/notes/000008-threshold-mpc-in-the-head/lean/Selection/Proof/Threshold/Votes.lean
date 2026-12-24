import Selection.Spec.ThresholdSanity
import Selection.Proof.Threshold.Algebra
/-! The winning condition as propositions. -/
namespace Selection.Thr
open Faest Protocol
variable {G : Protocol} {votes : List (Vote G)}

theorem complete_iff {v : Vote G} : G.complete votes v = true ↔
    ∀ i ∈ G.members v.Q, i ∉ G.corrupt → ∃ u ∈ votes, u.sid = v.sid ∧ u.Q = v.Q ∧ u.msg = v.msg ∧ u.party = i := by
  simp only [complete, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact forall_congr' fun i => imp_congr_right fun _ => Classical.or_iff_not_imp_left

theorem signed_iff {msg} : G.signed votes msg = true ↔ ∃ v ∈ votes, v.msg = msg ∧ G.complete votes v = true := by
  simp only [signed, List.any_eq_true, decide_eq_true_eq]

theorem singleUse_iff : G.singleUse votes = true ↔ ∀ u ∈ votes, ∀ v ∈ votes,
    G.complete votes u = true → G.complete votes v = true → u.sid = v.sid → u.digest = v.digest := by
  simp only [singleUse, List.all_eq_true, decide_eq_true_eq, and_imp]

end Selection.Thr

namespace Selection.Protocol.Sanity
open Thr

theorem conditionsMean : ConditionsMean := fun G votes => by
  refine ⟨fun msg => ?_, ?_⟩
  · rw [signed_iff]
    constructor
    · rintro ⟨v, hv, rfl, h⟩
      exact ⟨v.sid, v.Q, ⟨v, hv, rfl, rfl, rfl⟩, complete_iff.1 h⟩
    · rintro ⟨_, _, ⟨v, hv, rfl, rfl, rfl⟩, h⟩
      exact ⟨v, hv, rfl, complete_iff.2 h⟩
  · rw [singleUse_iff]
    simp only [complete_iff]
    exact ⟨fun h u hu v hv a b => h u hu v hv a.2 b.2,
      fun h u hu v hv a b => h u hu v hv ⟨⟨u, hu, rfl, rfl, rfl⟩, a⟩ ⟨⟨v, hv, rfl, rfl, rfl⟩, b⟩⟩

end Selection.Protocol.Sanity
