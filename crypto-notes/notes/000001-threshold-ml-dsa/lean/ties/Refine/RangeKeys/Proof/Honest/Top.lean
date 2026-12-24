import Refine.RangeKeys.Proof.Honest.Ends
import Refine.RangeKeys.Proof.Honest.Greets
import Refine.RangeKeys.Proof.Honest.Invites
import Refine.RangeKeys.Proof.Honest.Checks
import Refine.RangeKeys.Proof.Honest.Decodes
import Refine.RangeKeys.Proof.Honest.Plans
import Refine.RangeKeys.Proof.Honest.Lays
import Refine.RangeKeys.Proof.Honest.Gathers
import Refine.RangeKeys.Proof.Honest.Keys
import Refine.RangeKeys.Proof.Honest.Cards
import Refine.RangeKeys.Proof.Honest.Answers
import Refine.RangeKeys.Proof.Honest.Combines
import Refine.RangeKeys.Proof.Honest.Again
/-! # All facts on the honest run -/
namespace Refine.RangeKeys.Honest

theorem facts (R : Run) : Facts R := by
  have I : R.Joins → R.Invites := fun h => invites h (greets h.toFair)
  have C : R.Deals → R.Checks := fun h => checks h (greets h.toFair) (I h.toJoins)
  have S : R.Deals → R.Gathers := fun h => gathers h (I h.toJoins) (C h) (decodes h.toFair)
  exact ⟨greets, I, C, fun h => plans h (greets h.toFair) (I h.toJoins) (C h) (decodes h.toFair) (lays h.toFair), lays, S,
    fun h => keys h (greets h.toFair) (I h.toJoins) (C h) (lays h.toFair) (S h), cards,
    fun h => answers h (greets h.toFair) (I h.toJoins) (C h) (lays h.toFair) (S h), fun h => combines h (decodes h),
    fun h => again h (greets h.toFair) (I h.toJoins) (C h) (lays h.toFair) (S h), decodes⟩

end Refine.RangeKeys.Honest
