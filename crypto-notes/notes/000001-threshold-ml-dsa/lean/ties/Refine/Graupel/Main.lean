import Refine.Graupel.Statement
import Refine.Graupel.Statement.Game
import Refine.Graupel.Proof.Prepare
import Refine.Graupel.Proof.Open
import Refine.Graupel.Proof.Share
import Refine.Graupel.Proof.Respond
import Refine.Graupel.Proof.Coordinator
import Refine.Graupel.Proof.Approve
import Refine.Graupel.Proof.Game
import Refine.Graupel.Proof.Hash
import Refine.GraupelFhe.Main
import Refine.Graupel.Proof.Readers
import Refine.Graupel.Proof.Unforgeable
import Refine.Graupel.Proof.Corollaries
import Refine.Graupel.Proof.Matches
import Refine.Graupel.Proof.Rate
import Refine.Graupel.Proof.Deliver
/-! # The crate graupel refines the model Graupel: the theorems

The claims stand in Statement (the calls of parties and coordinator, and stored keys), Statement.Hash (the bodies of the
hashes), Statement.Game (the game on the crate's calls), Statement.Unforgeable and Statement.Corollaries (the bounds in
that game), Statement.Matches (the model's honest coordinator) and Statement.Delivers
and Statement.Rate (an honest run). Release, Start and Kmac have the count at a true release, other starts with a key from seeds,
and the PRF at KMACXOF256. -/
namespace Refine.Graupel.Main
open Refine.Graupel

/-- Each call of a party takes the model's step or aborts by the tie's own rule. -/
theorem parties : Parties := fun C s r h =>
  ⟨starts C s r h, opensCoin C s r h, commitsNonces C s r h, finishes C s r h, opensW C s r h, sharesStatistic C s r h,
    responds C s r h, abandons C s r h, refusesTable C, shows C, approves C⟩
/-- The calls of parties and coordinator, and the stored keys. -/
theorem refines : Claim := ⟨parties, fun C => ⟨prepares C, signs C⟩, keys, readers⟩
/-- The crate's hashes are the standard functions under their labels. Distinct inputs of the model's PRF and of each
labelled oracle (on parts below 2 ^ 61 bytes), and well-formed inputs of the model's hash other than sharings and blocks, reach them as distinct
strings. Each labelled oracle has labels of its own, and any table may stand for the oracles. -/
theorem hashes : Hash.Claim := Hash.claim
/-- The game played on the crate's calls gives each adversary at most the chance of one that plays the model's game with
no more oracle calls and messages. -/
theorem carried : Carried := carried_of parties
/-- The bounds of the model's theorems hold for the game on the crate's calls, at both moments. -/
theorem unforgeable : Unforgeable := unforgeable_of carried
/-- So do its forms with lattice problems, LWE or the stock scheme in place of two terms. -/
theorem corollaries : Corollaries := corollaries_of carried
/-- The solvers of these forms make a bounded count of calls. -/
theorem counts : Counts := counts_of carried
/-- The coordinator's specification is the model's honest coordinator, and its last call gives the candidate signature. -/
theorem matching : Matches := Refine.Graupel.matching
/-- An honest run on the crate's calls ends in a valid signature at least as often as the model's run is lucky. -/
theorem delivers : Delivers := delivers_of parties refines.2.1
/-- So the model's rates of signing hold for that run, with a last call that reads the table. -/
theorem rate : Rate := rate_of delivers
/-- The engine of src/assembled.rs meets the law that the claims on parties ask. -/
theorem engine : Refine.GraupelFhe.Assembles := Refine.GraupelFhe.engine_is_evaluator
end Refine.Graupel.Main
