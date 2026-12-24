import Graupel.Moves.Statement.Claim
import Graupel.Statement.Costs
/-! # Graupel under adaptive corruption across resharing: the reductions as single layers, and what they ask

Each reduction is one composed layer, which runs the adversary once. Lean counts calls, and no time or memory. The work
outside the counts is that of Adaptive.Whole.Statement.Costs and Adaptive.Keys.Statement.Costs, with the additions below. The
figures are for 2 ^ 64 moves and are counted by hand from the code as written.

Each reduction draws an ML-KEM key pair for each of the 128 places of each committee, and no cap bounds the number of
committees. It makes and opens capsules by the functions of kem, which may be any functions, so the terms have content where
these are code. The reductions to the hash and to IND-CCA play the whole game, with the dealer and the evaluator. After the
ideal key generation they draw from the sampler that the adversary names, as the two solvers on the table do, and these terms
have content only where the sampler is code. The bound sums over n r solvers of IND-CCA for each member of each committee r.
This is 2 ^ 40 solvers for two committees of 128 with the cap of 2 ^ 32 requests on each. It is about 2 ^ 38 solvers for a
chain of 2 ^ 22 moves between committees of 128 with the cap of 512 on each. The key-only forger makes about 2 ^ 94 calls of
the hash, where that for one committee makes 2 ^ 93.

In a run that moves a sharing of the key, the layer toSign draws the streams of up to 2 ^ 14 pairs. At the first list it draws
the bytes of 40 blinds for up to 127 dealers and 40 discrete Gaussians. Up to 127 machines of each committee may be corrupted
below its threshold. At each such corruption, front walks the attempts and views of all committees, and toSign walks all
chains and all runs, under 2 ^ 134 tests in all. An index by committee skips those of other committees.

The functions on parties in Deal.Stock are vectors that are computed once, when they are set, and so is each value of listOf
that all entries of a vector share. Then toSign runs listOf at most
256 times in a run: 129 times at the first list, and once at each later corruption of a new party. This is 2 ^ 40 times for
2 ^ 32 runs, each time with 2 ^ 20.8 products modulo Q and three products in the ring. Without stored vectors, a corruption
would run listOf again for each earlier one. A read after k corruptions would then run it about 2 ^ k times, which is over
2 ^ 147 products for one run at the threshold 128.

The last step of front decides Fit from the log, so each solver below front makes this test once, at the end. No claim writes
a program for it, but all that it reads lies in the log. One walk of the log for each of the 2 ^ 32 requests finds the steps
of its run. A comparison of all pairs of these runs finds the machines that hold a share. Each dealing of such a machine
takes two walks for each of 128 old parties, and each committee of the key takes one walk for each of its 128 places. This is
under 2 ^ 105 tests. With an index by machine and by request, one walk is enough. The function fed tests an equality of
types, which code does not need, since a step draws strings alone.

The key stores log each read of the PRF, up to 2 ^ 16 entries for each move and one for each call of the adversary, and they
search this log at each read. For q calls of the PRF this is about (q + 2 ^ 80) ^ 2 / 2 tests, which passes 2 ^ 181 from
2 ^ 91 calls on. The reductions to the hash and to IND-CCA also test all pairs of hashed inputs before each call of a store,
about 2 ^ 218 tests. So all terms have content only for an implementation that indexes these records, which no claim writes. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive (After.toCore After.toInner After.toStatic After.toBlocks After.toLock After.toForger)
open Graupel.Adaptive.After (Drift)
variable {S : Source} (D : Drift S) {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (rel : Bool)

namespace Solver
variable (S) in
/-- The solver of IND-CCA for the machine s and capsule number j for it. -/
def capsule (s : Seat L) (j : ℕ) :=
  (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()).comp (toCca F s j)
variable (S) in
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front F S).comp (Wide.imitate L S F.base)).comp (Sums.toSign L E S)
def tableless := (central S F).comp (After.toCore D)
def freshBlocks := (tableless D F).comp (After.toInner D)
/-- The solvers of the generator and for lock secret m, and the key-only forger. -/
def generator := (tableless D F).comp (After.toBlocks rel D)
def lock (m : Fin 5) := ((freshBlocks D F).comp (After.toLock rel D)).comp (Adaptive.Centre.reduction (Sign.setup caps engine) m)
def forger := ((freshBlocks D F).comp (After.toStatic D)).comp (After.toForger rel D)
/-- The solvers of ring-LWE under the opening key and of circular security, after the dealer and after the ideal key generation. -/
def Dealt.opening := (central dealer F).comp (Adaptive.After.Dealt.toOpening rel)
def Dealt.circular := (central dealer F).comp (Adaptive.After.Dealt.toCircular rel)
def Ideal.opening := (central ideal F).comp (Adaptive.After.Ideal.toOpening rel)
def Ideal.circular := (central ideal F).comp (Adaptive.After.Ideal.toCircular rel)
set_option exponentiation.threshold 500 in
/-- The layers give the advantages that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) rel,
  (∀ S (D : Drift S) (A : Adversary F S), let B := Moves.central F A
    (∀ δ γ (n : L.Place → ℕ), let N : ℝ := 256 * ∑ r, n r; advKem F A δ γ n = ∑ s : Seat L with s.2.val < L.n s.1, ∑ j ∈ range (n s.1),
      (|kem.cca ((capsule S F s j).run A)| + δ + N * γ) + N ^ 2 * γ) ∧
    Adaptive.After.advGenerator rel D B = advantage Graupel.generator ((generator D F rel).run A ()) ∧
    Adaptive.After.advLock rel D B = ∑ m, advantage lockLwe ((lock D F rel m).run A ()) ∧
    Adaptive.After.advForgery rel D B = World.rom.nma65 true ((forger D F rel).run A)) ∧
  (∀ A : Adversary F dealer, Adaptive.After.Dealt.table rel (Moves.central F A) =
    advantage openingLwe ((Dealt.opening F rel).run A ()) + advantage Graupel.circular ((Dealt.circular F rel).run A ())) ∧
  ∀ A : Adversary F ideal, Adaptive.After.Ideal.table rel (Moves.central F A) =
    advantage IdealKeygen.openingLwe ((Ideal.opening F rel).run A ()) + advantage IdealKeygen.circular ((Ideal.circular F rel).run A ())
end Solver
open Solver in
/-- For an adversary with at most qH oracle calls, M other moves and n r requests that name committee r, for both sources and
all counts: the four solvers on the table ask once; each solver of IND-CCA asks to open at most 256 times the sum of all n r
capsules; the solver of the generator asks for at most 2 ^ 64 blocks, and that of each lock secret for at most
2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most qH + 2 ^ 30 (M + 1) times. The reduction to the hash
asks nothing of a game. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (rel : Bool),
  (∀ A, Asks ((Dealt.opening F rel).run A ()) 1 ∧ Asks ((Dealt.circular F rel).run A ()) 1) ∧
  (∀ A, Asks ((Ideal.opening F rel).run A ()) 1 ∧ Asks ((Ideal.circular F rel).run A ()) 1) ∧
  ∀ S (D : Drift S) (A : Adversary F S) (qH M : ℕ) n, Sized L → Bounded F A qH M n →
    (∀ s j x, Asks ((capsule S F s j).run A x) (256 * ∑ r, n r)) ∧ Asks ((Solver.generator D F rel).run A ()) (2 ^ 64) ∧
    (∀ m, Asks ((lock D F rel m).run A ()) (2 ^ 60 * 768 * 64)) ∧ ∀ x, Asks ((forger D F rel).run A x) (qH + 2 ^ 30 * (M + 1))
end Graupel.Reshare.Moves
