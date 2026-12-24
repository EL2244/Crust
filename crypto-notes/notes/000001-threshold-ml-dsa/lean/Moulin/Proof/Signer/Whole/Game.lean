import Moulin.Model.IdealSigner
/-! # The random function H above the engine

This module defines `hash`, the call to the random function H through its oracle, for the steps after the final check
of the engine. `MoulinUnaided.Whole.Steps` defines the game for these steps. -/
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Common (Game)
open Moulin.Proof.Box (Ora X)

/-- The random function H, called through its oracle. -/
def hash (y : Bytes) : X Out := call (Ora.h y)

end Moulin.Proof.Up
