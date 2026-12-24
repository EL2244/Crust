import Refine.Graupel.Statement.Readers
/-! # The crate graupel refines the model Graupel

Statement/Bytes writes the model's messages as bytes, Oracles reads the crate's hashes as the model's, Engine says what
the protocol needs of an engine, and Party, Coordinator and Readers hold one claim for each public call of party.rs,
coordinator.rs and key.rs. Statement/Hash speaks of
the bodies of the hashes, and Statement/Game of the security game on the crate's calls.
Statement/Unforgeable joins that game to the model's bound, Statement/Corollaries gives the forms of the bound with
other problems and the solvers' counts of calls, and Statement/Matches joins the coordinator's specification to the
model's honest coordinator. Statement/Release counts at a true release, Statement/Start takes other starts and a key from seeds, and Statement/Kmac reads the
term on the PRF at KMACXOF256. Statement/Delivers says that a lucky run on the crate's calls ends in a signature.

Statement/Stored has claims of its own on records at rest, the mark and key files. No game runs these calls, and no term on the
PRF counts the mark, a value under the coin key. Outside all claims: the dealer, the loading of the table, the circuit inside the engine (of which the model's bound
assumes Evaluator.Correct), and the hashes of a table and of a block. The field table.hash of a
loaded table is free, so RefusesTable speaks of a table whose hash differs, not of a table whose rows differ. The hashes
of a key and of a report are SHA3-512 by Statement/Hash, but the model's input sharing holds all of t where the key's
identifier hashes t1 alone, and no term of the bound covers collisions of sharings or reports. Statement/Rate has a rate of signing for one attempt, with terms that no claim bounds and a last call that is not the crate's. No other rate is
proved, and in an honest run the last call is read on the table of the oracles by a premise, which the crate's own call
meets on the standard oracles. -/
namespace Refine.Graupel
def Claim : Prop := Parties ∧ Coordinators ∧ Keys ∧ Readers
end Refine.Graupel
