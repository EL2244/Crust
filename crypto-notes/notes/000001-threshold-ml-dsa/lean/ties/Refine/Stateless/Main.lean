import Refine.Stateless.Statement
import Refine.Stateless.Proof.Pieces
import Refine.Stateless.Proof.Tags
import Refine.Stateless.Proof.Sign
import Refine.Stateless.Proof.Evaluates
import Refine.Stateless.Proof.Calls
import Refine.Stateless.Proof.Sets
import Refine.Stateless.Proof.GameTop
import Refine.Stateless.Proof.Count
import Refine.Stateless.Proof.Forger.Top
import Refine.Stateless.Proof.Bodies
import Refine.Stateless.Witness.Outside
import Refine.Stateless.Witness.Keys
import Refine.Stateless.Witness.Play
import Refine.Stateless.Witness.Skip
import Refine.Stateless.Witness.Others
import Refine.Stateless.Witness.Macs
import Refine.Stateless.Witness.States
import Refine.Stateless.Witness.Stored
import Refine.Stateless.Witness.Loads
/-! # The tops of the tie of nunatak-stateless -/
namespace Refine.Stateless
theorem refines : Claim := ⟨pieces, tests, tags, evaluates, calls⟩
theorem simulates : Code.Simulates := Code.simulates evaluates
theorem carried : Code.Carried := Code.carried evaluates
theorem counted' : Code.Counted := Code.counted
theorem secure : Code.Secure := Code.secure_of carried
theorem macForged : Code.Forged := Code.Forger.forged
theorem securePrf : Code.SecurePrf := Code.Forger.securePrf_of secure
theorem bodiesRun : Joins := joins
theorem callsExist : Nonempty Code.Outside ∧ ∀ O, ∃ X T, @Runs X O ∧ @Draws X T ∧ ∀ k p x n, T.prf k p x n ≠ 0 :=
  Witness.outside
theorem honestSigns : Witness.Signs := Witness.signs evaluates
theorem constantForges : Witness.Forges := Witness.forges
theorem skipSigns : Witness.Skips := Witness.skips evaluates
theorem constantWins : Witness.Won := Witness.won evaluates
theorem constantLoud : Witness.Loud := Witness.loud
theorem zerosForged : Witness.LoudMac := Witness.loudMac securePrf
theorem zerosBroken : Witness.LoneMac := Witness.loneMac
theorem onesKept : Witness.QuietMac := Witness.quietMac
theorem pairForged : Witness.LoudPair := Witness.loudPair
theorem skipRefused : Witness.Refuses := Witness.refuses evaluates
theorem startsOnReports : Witness.Directed := Witness.directed evaluates
theorem reportsMet : Witness.Sealed := Witness.sealed
theorem answersInsider : Witness.Insider := Witness.insider evaluates
theorem premisesWhole : Witness.Whole := Witness.whole
theorem premisesMet : Witness.Met := Witness.met
theorem statesExist : Witness.Begins := Witness.begins
theorem partialKeysExist : Witness.Marked := Witness.marked
theorem namedKeysExist : Witness.Calm := Witness.calm
theorem premisesLoad : Witness.Loaded := Witness.loaded
theorem importDecodes : Witness.Imported := Witness.imported
theorem runsExist : Witness.Caches := Witness.caches
theorem stepsReady : Witness.Prepared := Witness.ready_met
theorem setFixed : Fixes := Sets.fixes

end Refine.Stateless
