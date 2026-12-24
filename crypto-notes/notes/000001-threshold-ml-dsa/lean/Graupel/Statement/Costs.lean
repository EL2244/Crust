import Graupel.Statement.Claim
/-! # Graupel: what the reductions ask of their problems

Lean counts calls, and no time or memory. The reductions below run the adversary once, and a problem's game answers
each of their calls. The work below lies outside the counts, so each advantage in the bound is that of a solver that
does this work beside the adversary's own. The work grows with the blocks and attempts that the adversary starts, and
the figures below are those at the caps.

For an implementation that indexes its lists, the largest work is the evaluator's. Each reduction plays the honest
parties, so it runs E on their blocks, and E may be any function, as may the hash and the PRF. So the terms have
content where these are code. As written, two layers evaluate each block, and others call E again at each step of an
attempt. An implementation keeps the result and evaluates once for each block at each party, which is how the cap
counts blocks. Section 3 of proofs/graupel.md prices one evaluation at under 2^37 processor cycles (measured), so about 2^101
cycles at the cap of 2^64 blocks. Each reduction holds the code of all honest builds. At steps W2 and W3 it also
calls the party's build for the encryptions of v and 1 - b, and at step W3 for the
party's five products with the lock's rows, and hashes their halves c1, once for each party and attempt, so up to 2^66.8 times at
the caps. For the reference code the evaluations still lead: on eight threads the five products take 5.8 ms, beside
3.9 s for a block of seven attempts (measured).

No reduction draws a table over all inputs of an oracle: private oracles are drawn as they are read. The largest draw
is that of the lock's reductions, 17 families of 3,077 matrices (about 2^31.7 values) for each attempt. They keep 16
of them, 2^91.6 values at the cap of 2^60 attempts. These reductions, the generator's and the key-only forger also
keep the streams of each block, 2^20.6 values a block and 2^84.6 at the cap. A quantum run reads all these values in
superposition. Each call of the commitment oracle searches the list of commitments opened so far (2^67 at the caps), and the reduction to
the hash keeps all that honest parties hashed, and tests all pairs at the end. Whole blocks are among it, and the five
halves of each step W3 (1.6 MB a step, so 2^87.4 bytes at the caps). The reductions compute with real numbers and draw
exact discrete Gaussians, some on the grid 2^-400. The reduction to key-only forgery also moves
centres by a continuous Gaussian, and it reads two public functions on the 2^38.3 residues modulo P^4, which an
implementation must tabulate (about 2^72 gates once and 2^27 for each attempt, so 2^87 at the cap, by the estimate in section 3 of proofs/graupel.md). The
tables depend on no key and on no instance of a problem. -/
open Graupel.Reductions
noncomputable section
namespace Graupel
open Classical Finset Function Common
open Graupel.Proof.Two

/-- The program makes at most n calls on each path. -/
abbrev Asks {Q β : Type} {R : Q → Type} (P : Prog Q R β) (n : ℕ) : Prop := Law.Calls (fun _ => true) P n
/-- For an adversary with at most qH calls of oracles and M messages: the reduction to the PRF asks for at most
2 ^ 14 (M + 2) values; those to the opening key and to circular security ask once; the reduction to the generator asks for
at most 2 ^ 64 blocks, and that to each lock secret for at most 2 ^ 60 * 768 * 64 rows; and the key-only forger calls the
hash at most qH + 2 ^ 23 (M + 2) times. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  Bounded F T N A qH M →
  Asks ((toPrf F T N .opened C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks ((toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run ((toLock caps engine).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((toForger caps engine).run (freshBlocks F T N C A) x) (qH + 2 ^ 23 * (M + 2))
end Graupel
