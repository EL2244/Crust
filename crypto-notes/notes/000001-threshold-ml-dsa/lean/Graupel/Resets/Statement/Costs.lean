import Graupel.Resets.Statement.Claim
import Graupel.Statement.Costs
/-! # Graupel under copies: what the reductions ask of their problems

Lean counts calls, and no time or memory. The reductions run the adversary once, and a problem's game answers each of
their calls. The work below lies outside the counts, so each advantage in the bound is that of a solver that does this
work beside the adversary's own.

The caveats of Graupel.Statement.Costs and Adaptive.Whole.Statement.Costs hold here too. Each reduction plays the honest
processes, so it runs the evaluator E, the hash and the PRF under the keys of corrupt parties, which may be any
functions. So the terms have content where these are code.

The figures of those files are at the caps, but copies make much of the work grow with the number M of moves. The figures
here are computed from the code, at M = 2 ^ 64. A reduction evaluates up to 8 blocks at each step B3 of each process, and
the layer toSign evaluates again for each opened attempt, up to 56 times for a move. The nine solvers below the ideal
signer run at most 2 ^ 64 evaluations if they keep the blocks of each start and list. The reductions to the PRF and to
the hash play the game to its end, also above the caps, which gives up to 2 ^ 67 evaluations, about 2 ^ 104 cycles. A hit
signer may run steps W2 and W3 on any number of views. One such move costs up to 280 products and 2 ^ 21 draws, and the
reductions keep its halves, 2 ^ 90.4 bytes in all. The reductions to the PRF and to the hash keep all processes with their
steps, and the first reads the budget, the caps and the signed messages from them at the end. As written, the searches
are quadratic in M. The largest are the tests Clashes and Bars of the rules (2 ^ 141.6 steps), the search for a collision
(2 ^ 145.6 pairs) and the test Chain in the verdict, and the rules also scan their views, tasks, batches and lists. Each
call of the commitment oracle also scans the shown openers, which gives 2 ^ 194.8 tests at 2 ^ 128 calls (by hand). These
exceed the level that the bound shows, so the terms have content for implementations that index their tables. The layer
front sends at most 7,226 requests for a move, and the rules keep the first answer to each. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Falls Graupel.Proof Graupel.Adaptive

/-- For an adversary with at most qH oracle calls and M other moves, and for all counts: the reduction to the PRF asks for
at most 2 ^ 14 (M + 2) values; those to the opening key and to circular security ask once; the reduction to the generator
asks for at most 2 ^ 64 blocks, and that to each lock secret for at most 2 ^ 60 * 768 * 64 rows; and the key-only forger
calls the hash at most qH + 2 ^ 22 (M + 1) times. The reduction to the hash asks nothing of a game. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary E) (qH M : ℕ) (k : Count),
  Bounded A qH M → let B := central F T N C A
  Asks ((toPrf F T N C k).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks ((Signer.toOpening k.late).run B ()) 1 ∧
  Asks ((Signer.toCircular k.late).run B ()) 1 ∧
  Asks ((Signer.toBlocks caps engine k.late).run (Signer.tableless B) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Centre.reduction (Sign.setup caps engine) m).run ((Signer.toLock caps engine k.late).run (Signer.freshBlocks B)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((Signer.toForger k.late).run ((Signer.late caps engine).run (Signer.freshBlocks B)) x) (qH + 2 ^ 22 * (M + 1))
end Graupel.Resets
