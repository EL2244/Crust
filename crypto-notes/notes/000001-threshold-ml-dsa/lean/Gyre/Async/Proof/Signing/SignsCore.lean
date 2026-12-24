import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.AcceptBits
import Gyre.Async.Proof.Runs.RunTrue
import Common.Regularity.Proof.Ring
/-! # The values of the attempt that signs

This module fixes a choice of fresh values, `pat`. With these values, attempt 0 is live and its nonce y equals its mask
m. So the test in step 7 accepts it under each key in range, each matrix and each challenge. -/
open Common
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.JoinRun Classical

/-- The fresh value at index `u`. Among the values that give bits, it is 1 for a bit 1 and -1 for a bit 0. All later values
are 1. These are the fresh values under which the first attempt signs. -/
def pat (u : ℕ) : Fq := if JoinAccept.bitN u = 1 ∨ 80453 ≤ u then 1 else -1

end Gyre.Async.Base.Wit
