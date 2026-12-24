import Refine.GyreHelpedBatch.Proof.Play.Model
import Refine.GyreHelpedBatch.Proof.Play.Batch
import Refine.GyreHelpedBatch.Proof.Play.Hand
import Refine.GyreHelpedBatch.Proof.Play.Take
import Refine.GyreHelpedBatch.Proof.Play.TakeNonce
import Refine.GyreHelpedBatch.Proof.Play.Sign
import Refine.GyreHelpedBatch.Proof.Play.Draws
/-! # The step for each request -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X

theorem steps [Wide] (c : Scene) (O : Oracles) (key : Keys c) : (a : Ask c) → Step O key a
  | .model mv => step_model mv
  | .start j r t => step_start O key j r t
  | .round n b => step_round O key n b
  | .handOff n b => step_handOff n b
  | .enrol i r => step_enrol i r
  | .nonce i r => step_nonce i r
  | .take i r b => step_take i r b
  | .round1 i r msg b => step_round1 i r msg b
  | .round2 i r b => step_round2 i r b
  | .round3 i r b => step_round3 i r b
end Refine.GyreHelpedBatch.Play
