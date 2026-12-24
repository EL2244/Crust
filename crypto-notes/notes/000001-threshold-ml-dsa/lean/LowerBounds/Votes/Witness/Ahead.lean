import LowerBounds.Votes.Statement.Network
/-! # Control: a block that the voters know ahead needs no new signature -/
noncomputable section
namespace LowerBounds.Votes.Network.Witness
open Classical Finset

/-- All 25 parties have voted before any proposal, and the node accepts at once. -/
def ahead : Chain 25 Unit Unit Unit where
  P := 0
  l := 1
  ne := by decide
  μ := PMF.pure ()
  start _ := 0
  D := 0
  calm := ⟨fun t _ _ => t + 1, fun _ _ _ => Nat.lt_succ_self _⟩
  code _ _ _ _ _ := ()
  voted _ _ _ := True
  accepts _ _ := True
  recovers _ _ _ := ∅

/-- All premises of the count hold with no error but `VotesInformed`, and the node always accepts on no signature. -/
theorem known_ahead : ahead.OneHop ∧ ahead.Safe 17 0 ∧ ahead.ReadsSignatures ∧ ¬ ahead.VotesInformed ∧
    ahead.Pr (fun ω => ahead.accepts ω (ahead.seen ω) ∧ (ahead.signers ω).card < 17 - 2) = 1 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => Nat.succ_pos _, fun S h => absurd (h ()) ?_, fun _ _ _ _ _ _ _ => trivial, fun h => ?_, ?_⟩
  · rw [filter_true_of_mem (s := univ) fun x _ => show ahead.voted () x (ahead.inbox S () ahead.D x) from trivial]; simp
  · rcases h ahead.calm () 0 (by decide) trivial with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact Nat.not_succ_le_zero _ h
  · simp [Chain.Pr, Chain.signers, ahead]

end LowerBounds.Votes.Network.Witness
