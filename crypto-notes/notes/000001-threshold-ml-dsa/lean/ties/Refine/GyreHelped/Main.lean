import Refine.GyreHelped.Proof.Assemble
import Refine.GyreHelped.Proof.Completes
import Refine.GyreHelped.Proof.Frames
import Refine.GyreHelped.Proof.Game
import Refine.GyreHelped.Proof.GameLinks
import Refine.GyreHelped.Proof.Gone
import Refine.GyreHelped.Proof.HandsOff
import Refine.GyreHelped.Proof.Hash
import Refine.GyreHelped.Proof.Hides
import Refine.GyreHelped.Proof.OnCode
import Refine.GyreHelped.Proof.Once
import Refine.GyreHelped.Proof.SendsOnce
import Refine.GyreHelped.Proof.Oracle
import Refine.GyreHelped.Proof.Verifies
/-! # Top theorems on the crate gyre-helped -/
namespace Refine.GyreHelped

theorem refines : Claim := fun _ => ⟨makesPublic, makesKeys, getters, formats, tests, assembles, requests, sends, collects, accepts',
  signs, pins, drops, leads, hashes, realPlays, anyPlays⟩
theorem consequences : Consequences := fun _ =>
  ⟨columns, handsOff, isHandoff, hides, completes, runsOnCode, verifies, carries, unforgeable, links, stores, once, gone, sendsOnce,
    frames, eachKey, lifts, unforgeableRO⟩
end Refine.GyreHelped
