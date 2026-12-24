import LowerBounds.Signer.Proof.Stay
import LowerBounds.Signer.Proof.Restart
import LowerBounds.Signer.Proof.Helpers
import LowerBounds.Signer.Proof.Spoiled
import LowerBounds.Signer.Proof.Lag
import LowerBounds.Signer.Proof.Delays
/-! # Bounds on a signer beside a chain -/
namespace LowerBounds.Signer

/-- Delivery alone gives no signature if leavers stop by height, votes wait for nothing else, and the network can part
other items from votes. -/
theorem deadline : Deadline.Claim := Deadline.Proof.deadline

/-- The holders of a prepared object open each response that spends it. -/
theorem holders : Restart.Holders := Restart.Proof.holders

/-- If what the holders see fits two values of the object, the response is correct for one at most. -/
theorem stall : Restart.Stall := Restart.Proof.stall

/-- An opened response gives the key if the challenge is invertible. -/
theorem keyUnit : Restart.KeyUnit := Restart.Proof.keyUnit

/-- At ML-DSA-65 an opened response gives a short key for each nonzero challenge. -/
theorem keyShort : Restart.KeyShort := Restart.Proof.keyShort

/-- The events of parties that are cut off may be listed last. -/
theorem reorder : Restart.Reorder := Restart.Proof.reorder

/-- More than `f` silent or restarted parties leave at most `f` holders of what was prepared. -/
theorem restarts : Restart.Restarts := Restart.Proof.restarts

/-- The answers of all helpers fit the lost point and the point moved by any offset. -/
theorem tie : Helpers.Tie := Helpers.Proof.tie

/-- So each rule on the helpers' values misses the lost point with chance 1/2 or more in one of two cases. -/
theorem noRule : Helpers.NoRule := Helpers.Proof.noRule

/-- Given two honest runs, a party whose files keep nothing of the first signs twice, if chain and clock allow either
statement. -/
theorem twice : Restart.Twice := Restart.Proof.twice

/-- The adversary spoils `f` waves of batches in a row. -/
theorem spoiled : Spoiled.Claim := Spoiled.Proof.spoiled

/-- One more point does not repair a batch for a rule with no check. -/
theorem late : Spoiled.Late := Spoiled.Proof.late

/-- Final blocks of the model of Simplex lie on one chain. -/
theorem simplexSafety : Lag.Safety := Lag.Proof.safety

/-- If each packet takes one delay, all parties enter each view in one tick on one notarized parent. -/
theorem steady : Lag.Steady := Lag.Proof.steady

/-- The two runs behind the lag of one delay, at any view that all parties enter as `Lag.Enters` says. -/
theorem twoRuns : Lag.TwoRuns := Lag.Proof.twoRuns

/-- A signer of final blocks stays on the chain. -/
theorem weaker : Lag.Weaker := Lag.Proof.weaker

/-- For `f ≥ 2` and a timeout of three delays, a signer that stays on the chain in run 2 lags one delay in run 1. -/
theorem oneDelay : Lag.OneDelay := Lag.Proof.oneDelay

/-- The same for random worlds, with a guess of the party that signs. -/
theorem guess : Lag.Guess := Lag.Proof.guess

/-- So no such signer always lags less than one delay on the blocks that are due. -/
theorem notQuick : Lag.NotQuick := Lag.Proof.notQuick

/-- Each opening can cost one delay. -/
theorem delays : Lag.Delays := Lag.Proof.delays

/-- Members may stay, if a signature needs an item that is sent and read within one term. -/
theorem stay : Deadline.Stay := Deadline.Proof.stay

end LowerBounds.Signer
