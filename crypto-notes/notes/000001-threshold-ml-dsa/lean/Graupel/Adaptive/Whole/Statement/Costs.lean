import Graupel.Adaptive.Whole.Statement.Claim
import Graupel.Statement.Costs
/-! # Graupel under adaptive corruption: what the reductions ask of their problems

Lean counts calls, and no time or memory. The reductions run the adversary once, and a problem's game answers each of
their calls. The work below lies outside the counts, so each advantage in the bound is that of a solver that does this
work beside the adversary's own. The figures are those at the caps, and they are computed from the code as written.

The caveats of Graupel.Statement.Costs hold here too. Each reduction plays the honest parties, so it runs the evaluator
E and the hash F.hash, which may be any functions. So the terms have content where these are code. The work on blocks,
on the parties' builds, on the lock's matrices and on the forger's tables is that of the static reductions, and the
solvers of the lock's problem are those of Adaptive.Statement.Centre.

Corruptions add work. At each of the at most 127 corruptions the layer front sends 7,224 requests for each view and five
for each attempt of each party so far, which is under 2^21 M requests in all for M moves. Most of them are refused,
and an implementation that indexes its lists skips them. It then runs the corrupted party's earlier steps again, with their
evaluations. The layer toSign keeps 128 remainders for each of the 20,481 values of an attempt, 2^81.3 integers at the
cap of 2^60 attempts. At a corruption it walks all chains, draws one discrete Gaussian for each value in which the party
has a part, and keeps 320 bytes for each such value, up to 2^89.6 bytes in all. The draw of these bytes inverts the
party's sampler of noise (Adaptive.Statement.Coins), with 19 more discrete Gaussians for each value.

As written, the layer imitate draws the most. For each input of the pads and each corruption it draws and keeps 128 sets of
pads of 19,201 values each. That is 2^90 values with one input for each step, and up to 2^97 if the coordinator reports
another value to each signer. With one input for each step, the needed parts alone come to under 2^88 values. The reduction
to the hash keeps the table of the PRF, about 2^90 bytes, and all that parties hashed, whole blocks among it. As written it
tests all pairs at the end, about 2^140 of them, and sorting them by their hashes finds such a pair as well. At 2^64 moves
the forger makes about 2^93 calls of the hash, where the static one makes 2^87.

As written, the layers also search their records at each oracle call, up to 2^75.4 entries, and at moves, about 2^150 tests
in all. This is 2^203 tests at 2^128 calls, and it passes 2^181 from 2^106 calls on, or from 2^74 to 2^76 calls in bytes hashed
(code/calc/security/adaptive-graupel-work.py). So these terms have content at such counts only for an implementation that indexes its records and keeps
digests, which no claim writes. All solvers also count the requested attempts for the cap at each step by no written algorithm, which is about 2^140 steps by
sorting and 2^194 by pairs at 2^64 moves. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Graupel.Falls Graupel.Proof

/-- For an adversary with at most qH oracle calls and M other moves, and for both counts: the reductions to the opening
key and to circular security ask once; the reduction to the generator asks for at most 2 ^ 64 blocks, and that to each
lock secret for at most 2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most qH + 2 ^ 29 (M + 1) times.
The reduction to the hash asks nothing of a game. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (A : Adversary F T N) (qH M : ℕ) (rel : Bool),
  1 ≤ T → T ≤ N → N ≤ 128 → Bounded F T N A qH M →
  let B := central F T N A
  Asks ((Signer.toOpening rel).run B ()) 1 ∧
  Asks ((Signer.toCircular rel).run B ()) 1 ∧
  Asks ((Signer.toBlocks caps engine rel).run (Signer.tableless B) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Centre.reduction (Sign.setup caps engine) m).run ((Signer.toLock caps engine rel).run (Signer.freshBlocks B)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((Signer.toForger rel).run ((Signer.late caps engine).run (Signer.freshBlocks B)) x) (qH + 2 ^ 29 * (M + 1))
end Graupel.Adaptive
