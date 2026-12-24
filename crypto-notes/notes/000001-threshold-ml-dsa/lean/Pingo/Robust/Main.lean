import Pingo.Robust.Statement
import Pingo.Robust.Proof.Design.Shells
import Pingo.Robust.Proof.Design.Ends
import Pingo.Robust.Proof.Design.Sound
import Pingo.Robust.Proof.Design.Served
import Pingo.Robust.Proof.Design.Filled
import Pingo.Robust.Proof.Design.Numbers
import Pingo.Robust.Proof.Design.Met
import Pingo.Robust.Proof.Design.Rotations
import Pingo.Robust.Proof.Design.Ramp
import Pingo.Robust.Proof.Design.Short
import Pingo.Robust.Proof.Owner.Blinds
import Pingo.Robust.Proof.Owner.Algebra
import Pingo.Robust.Proof.Owner.Sound
import Pingo.Robust.Proof.Owner.Hides
import Pingo.Robust.Proof.Owner.Unshown
import Pingo.Robust.Proof.Owner.Ties
import Pingo.Robust.Proof.Disputes.Referee
import Pingo.Robust.Proof.Disputes.Game
import Pingo.Robust.Proof.Figures.Whole
import Pingo.Robust.Proof.Responses.Points
import Pingo.Robust.Proof.Responses.Masked
import Pingo.Robust.Proof.Responses.Norms
import Pingo.Robust.Proof.Responses.Priced
import Pingo.Robust.Proof.Responses.Kept
import Pingo.Robust.Proof.Figures.Loss
import Pingo.Robust.Proof.Figures.Small
import Pingo.Robust.Proof.Figures.Blocks
import Pingo.Robust.Proof.Figures.Strikes
import Pingo.Robust.Proof.Attempts.Forges
import Pingo.Robust.Proof.Attempts.Late
import Pingo.Robust.Proof.Rings.Sound
import Pingo.Robust.Proof.Rings.Blinds
import Pingo.Robust.Proof.Rings.Turned
import Pingo.Robust.Proof.Rings.Tosses
import Pingo.Robust.Proof.Many.Owner
import Pingo.Robust.Proof.Many.Lasting

/-! # Robust Pingo: the theorems -/
namespace Pingo.Robust

theorem turns : Robust.Turns := Proof.turns
theorem forges : Robust.Forges := Proof.forges
theorem forgerCalls : Robust.ForgerCalls := Proof.forgerCalls
theorem late : Robust.Late := Proof.late
theorem latentLaw : Robust.Latent := Proof.Design.latentHolds
theorem shellEnds : Robust.Ends := Proof.Design.endsHold
theorem sound : Robust.Sound := Proof.Design.sound
theorem served : Robust.Served := Proof.Design.served
theorem filledHolds : Robust.Filled := Proof.Design.filledHolds
theorem rowsHold : Robust.Rows := Proof.Design.rowsHold
theorem met : Robust.Met := Proof.Design.met
theorem fromRotations : Robust.FromRotations := Proof.Design.fromRotations
theorem inNumbers : Robust.InNumbers := Proof.Design.inNumbers
theorem onRamp : Robust.OnRamp := Proof.Design.onRamp
theorem lateOnRamp : Robust.LateOnRamp := by
  intro _ ρ h C U some N q m k n r c u caps K shape deal P A calls μ B x
  have l := late _ _ P μ N A
  rw [show x = _ from l.1 deal]
  exact onRamp ρ h C U some N q m k n r c u caps (P.early μ N A) (l.2 q m calls)
theorem blinds : Robust.Owner.Blinds := Proof.Owner.blinds
theorem blindsNear : Robust.Owner.BlindsNear := Proof.Owner.blindsNear
theorem complete : Robust.Owner.Complete := Proof.Owner.complete
theorem ownerSound : Robust.Owner.Sound := Proof.Owner.sound
theorem soundSum : Robust.Owner.SoundSum := Proof.Owner.soundSum
theorem hides : Robust.Owner.Hides := Proof.Owner.hides
theorem readsCorrupt : Robust.Owner.ReadsCorrupt := Proof.Owner.readsCorrupt
theorem unshown : Robust.Owner.Unshown := Proof.Owner.unshown
theorem noFrame : Robust.Pair.NoFrame := Proof.noFrame
theorem named : Robust.Pair.Named := Proof.named
theorem halvingRounds : Robust.Pair.Rounds := Proof.rounds
theorem gates : Robust.Pair.Gates := Proof.gates
theorem certificates : Robust.Pair.Certificates := Proof.certificates
theorem signatures : Robust.Pair.Signatures := Proof.signatures
theorem points : Robust.Points := Proof.points
theorem masked : Robust.Masked := Proof.masked
theorem short : Robust.Short := Proof.Design.short
theorem norms : Robust.Norms := Proof.norms
theorem vanishes : Robust.Vanishes := Proof.Owner.vanishes
theorem tieZero : Robust.TieZero := Proof.Owner.tieZero
theorem tied : Robust.Tied := Proof.Owner.tied
theorem priced : Robust.Priced := Proof.priced
theorem kept : Robust.Kept := Proof.kept
theorem loss : Robust.Loss := Proof.loss
theorem free : Robust.Free := Proof.free
theorem whole : Robust.Whole := Proof.whole
theorem blocks : Robust.Blocks := Proof.blocks
theorem added : Robust.Added := Proof.added
theorem strikes : Robust.Strikes := Proof.strikes
theorem unguessed : Robust.Owner.Unguessed := Proof.Rings.unguessed
theorem agreed : Robust.Owner.Agreed := Proof.Rings.agreed
theorem sketches : Robust.Owner.Sketches := Proof.Rings.sketches
theorem ringBlinds : Robust.RingBlinds := Proof.Rings.ringBlinds
theorem ringTrue : Robust.RingTrue := Proof.Rings.ringTrue
theorem ringSound : Robust.RingSound := Proof.Rings.ringSound
theorem imaged : Robust.Imaged := Proof.Rings.imaged
theorem turnedSum : Robust.TurnedSum := Proof.Rings.turnedSum
theorem hidesMany : Robust.Owner.HidesMany := Proof.Many.hidesMany
theorem unguessedMany : Robust.Owner.UnguessedMany := Proof.Many.unguessedMany
theorem lasting : Robust.Pair.Lasting := Proof.Many.lasting
theorem signaturesMany : Robust.Pair.SignaturesMany := Proof.Many.signaturesMany

end Pingo.Robust
