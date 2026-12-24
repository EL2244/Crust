import Refine.RangeKeys.Main
import Refine.RangeKeys.Proof.Honest.Top
import Refine.RangeKeys.Proof.Honest.Chosen
import Refine.RangeKeys.Proof.Honest.Real
import Refine.RangeKeys.Proof.Drawn.Top
import Refine.RangeKeys.Proof.Signed.Setup
import Refine.RangeKeys.Proof.Signed.Early
import Refine.RangeKeys.Proof.Signed.Late
import Refine.RangeKeys.Proof.Signed.Drive
/-! # The crate range-keys: honest runs sign -/
namespace Refine.RangeKeys.Main
open Honest

theorem honestSigns : HonestSigns := Honest.honestSigns facts
theorem bodiesMeet : BodiesMeet := Honest.bodiesMeet
theorem signsLive : SignsLive := Honest.signsLive facts (Drawn.drawn facts)
theorem keyNeeded : KeyNeeded := Honest.keyNeeded facts (chosen (fun R => (facts R).lays) (fun R => (facts R).greets)
  (fun _ => invites) (fun R => (facts R).combines) (fun R => (facts R).gathers) fun R => (facts R).answers)
theorem soundSigns : Witness.SoundSigns :=
  Signed.soundSigns Signed.setup (fun w _ _ S hg => Signed.early w S hg) fun w _ _ S hg => Signed.late w S hg

end Refine.RangeKeys.Main
