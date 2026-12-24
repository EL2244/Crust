import LowerBounds.Reject.Talk.Open.Proof.Drop
/-! # A weaker demand on the proof: the theorem -/
namespace LowerBounds.Reject.Talk

/-- A simulation of transcript and response gives one of the response alone, at the same error. -/
theorem weaker : Weaker := fun _ _ _ _ _ _ _ _ _ _ _ _ hP hk => responseKeyFree_of_keyFree hP hk

end LowerBounds.Reject.Talk
