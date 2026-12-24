import GyreHelped.Engine.Proof.Carry.Locals
import GyreHelped.Engine.Proof.Carry.Law.Run
import GyreHelped.Engine.Proof.Carry.Step.Quiet
import GyreHelped.Engine.Proof.Carry.Step.Proc
import GyreHelped.Engine.Proof.Carry.Step.Accept
import GyreHelped.Engine.Proof.Circuit.Draws
import GyreHelped.Engine.Proof.Carry.Step.Handoff
import GyreHelped.Engine.Proof.Carry.Step.Round3
import GyreHelped.Engine.Proof.Carry.Key.Coins
import GyreHelped.Engine.Proof.Carry.Parts.Link
import GyreHelped.Engine.Proof.Invariant
import GyreHelped.Engine.Proof.Carry.Sign.Theta
import GyreHelped.Engine.Proof.Carry.Key.Theta
/-! # One run at a time

`PerRun`, joined from its parts: the middle game's law, the law of the hand-off's draws, the coins of key generation, key
generation's and a signing batch's parts of the bijection of a cell, the join of the parts' links and every step of the link. -/
noncomputable section
namespace GyreHelped.Engine

/-- **One run at a time**, from the parts of the carry. -/
theorem perRun_of (hK : KeyTheta) : PerRun :=
  perRun (carries coinsAgreeInRuns (thetaExists hK signTheta keyLinkedLocal signLinkedLocal (linkOfParts invariant)) stepQuiet
    stepProc stepHandoff stepAccept stepRound) middleLaw Circuit.draws
/-- **One run at a time**: the game won under the `g`-th run that counts, with no luck, is at most as likely as the bare
layer against the simulator. -/
theorem perRun_holds : PerRun := perRun_of keyTheta
end GyreHelped.Engine
