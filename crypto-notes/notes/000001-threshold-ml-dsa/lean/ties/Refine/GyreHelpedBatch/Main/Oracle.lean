import Refine.GyreHelpedBatch.Proof.Play.Hashed.Join
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Costs
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Keys
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Code
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesEnd
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Model
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Rare
/-! # Top theorems on the game on the code under one random function -/
namespace Refine.GyreHelpedBatch.Play.Hashed

theorem lifts : Lifts := lifts_of (keysApart_of codeMid) relabels onlyOnce midModel rare
theorem unforgeable : Unforgeable := unforgeable_of lifts
theorem costs : Costs := costs_hold
end Refine.GyreHelpedBatch.Play.Hashed
