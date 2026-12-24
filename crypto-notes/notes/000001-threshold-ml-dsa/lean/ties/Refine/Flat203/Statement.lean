import Refine.Flat203.Statement.Held
import Refine.Flat203.Statement.Registered

/-! # The crate aggregate-flat-verify-203 refines the checks of flat Moraine at 203 bits

The claims of refinement bind the calls Held::hold, hold_bytes, keys and digest, formatted, the crate's own messages and
verify on held keys. They hold for each function in place of SHA-512. The kinds of refusals and their order are the
specification's, and the name of the failed test in a refused proof is not bound.

The claims read the default build, which has neither of the features threads and vector. There the macro spread is a loop, the macro
both is two checks that each run to their end, and Runner has no method. The constant PROVED_BUILD tells whether these features are off,
and a program that links the prover gets both. The crates mldsa and ct below are read under the translator's flag cfg(lean), which leaves
out wiping and barriers. The claims take that the crate's two files are the tables of Refine.Flat.Tables and that its test of these files
passes, so the refusal on changed files is not bound. The compiler tests the same digests, by a second SHA-512 that no claim reads.
They take too that a caller's views of keys and messages return with one answer each, and that memory does not run out.
The claims on the registered form stand in Statement/Registered. -/

namespace Refine.Flat203

/-- **Refinement of the forms on held keys.** These calls return on all bytes, formatted on texts of 2^30 bytes at most,
and give the verdict of Flat/Statement/Object, whose last test is the model's check. Frames are one to one, and each function frames some hash and streams. -/
def Refines : Prop := Holds ∧ HoldsBytes ∧ Listed ∧ Formats ∧ Verifies ∧ cells.withStreams.Apart ∧ Kept ∧ Framed

end Refine.Flat203
