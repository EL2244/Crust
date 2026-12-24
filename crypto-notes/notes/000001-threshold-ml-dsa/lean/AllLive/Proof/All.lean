import AllLive.Proof.Join.Rooted
import AllLive.Proof.Deal.Bytes
import AllLive.Proof.Deal.Cpa
import AllLive.Proof.Deal.Seeds
import AllLive.Proof.Deal.Blind
import AllLive.Proof.Sessions.Start
import AllLive.Proof.Sessions.Keys
import AllLive.Proof.Sessions.NamesTop
import AllLive.Proof.Sessions.Tokens
import AllLive.Proof.Sessions.Draw
import AllLive.Proof.Sessions.HideTop
import AllLive.Proof.Sessions.Redraw
import AllLive.Proof.Sessions.Apart
import AllLive.Proof.Sessions.FactorTop
import AllLive.Proof.Sessions.Once
import AllLive.Proof.Sessions.Exact
import AllLive.Proof.Sessions.Flat
import AllLive.Proof.Sessions.Box
import AllLive.Proof.Sessions.Relay
import AllLive.Proof.Sessions.Cheap
import AllLive.Proof.Box.WholeRun
import AllLive.Proof.Box.Fresh
import AllLive.Proof.Box.Late
import AllLive.Proof.Box.Reject
import AllLive.Proof.Box.Even
import AllLive.Proof.Box.KeyTop
import AllLive.Proof.Box.TargetTop
import AllLive.Proof.Box.Loop
import AllLive.Proof.Deal.Load
import AllLive.Proof.Facts.Smooth
import AllLive.Proof.Facts.Samples
import AllLive.Proof.Facts.Masks
import AllLive.Proof.Facts.Rate
import AllLive.Proof.Facts.Table
import AllLive.Proof.Facts.Input
import AllLive.Proof.Facts.Short
import AllLive.Proof.Facts.Rule
import AllLive.Proof.Facts.Pad
import AllLive.Proof.Facts.SharpSum
/-! # All steps together -/
namespace AllLive.Proof

theorem outerSteps : OuterSteps :=
  ⟨hidesBytes, loads, fakes, hidesSeeds, blinds, starts, hidesKeys, names, hidesTokens, draws, seals, redraws, parts, factors,
    onces, exacts, flats, boxes, relays, fewBad, samples, masks⟩
theorem boxSteps : BoxSteps := ⟨wholes, freshens, stages, rejects, evens, loops, keys, solves, filterRate⟩
theorem claim : Claim := join outerSteps boxSteps
theorem quantumBound : QuantumBound := quantum_of outerSteps boxSteps
end AllLive.Proof
