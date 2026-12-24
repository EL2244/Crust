import Graupel.Adaptive.Keys.Statement.Claim
import Graupel.Moves.Statement.Front
/-! # Graupel under adaptive corruption across resharing: unforgeability

The bounds of Adaptive/Keys hold across resharing, after a dealer whose output is altered and after the ideal key
generation, with three changes. The solver central runs the layers of this folder. The bound adds IND-CCA security of ML-KEM
once for each capsule that a member of a committee can get, with the rates of failure and of spread, which are premises with
no proof for ML-KEM-1024 (see Resharing/FromCca). And the term on keys is 3 calls / 2 ^ 257 in place of calls / 2 ^ 256. A
call of the PRF may meet the secret hk, two other hidden keys or the secret of a capsule, and a part of this price fits in
the room inside the power. No term grows with the number of sharings but those on ML-KEM. Their sum runs over all members of
the line, with the cap n r on the requests that name each committee r. The cap must hold in all runs, so a committee that
the adversary may or may not use counts in full: on a line of 2 ^ 22 committees of 128, an adversary that may spend 2 ^ 30
requests on any one of them pays 2 ^ (-115.8) for failures at the rate 2 ^ (-174.8) (computed). The game serves 2 ^ 32
requests in all, and an adversary loses nothing if it keeps its caps below this.

The claims follow Theorem C of proofs/adaptive-graupel.md, for a dealt key and for the ideal key generation of its Lemma 3,
on a line that is fixed at the start and for the protocol with the tag on the dealing. With this tag they also bear
committees that fall whole while no move toward them is agreed, as part (2) of Theorem 5.1 of proofs/second-committees.md
does. The real key generation of Theorem B and the protocol with no such tag are not covered.

The hash is a fixed function with a term for collisions. All other oracles are random and the adversary is classical. An
evaluator that passes no block meets the premise on the evaluator, and the floor of the bound is ε + 2 ^ (-136.6). The five
counts and their limits are those of Adaptive/Keys/Statement/Claim. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After (Drift)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source} (A : Adversary F S)

/-- The adversary against the game in which one ideal signer answers for all honest parties of all committees. -/
def central : Adaptive.After.Caller S := (Sums.toSign L E S).run ((Wide.imitate L S F.base).run ((front F S).run A))
/-- The chance that the reduction finds a collision of the hash. -/
def advCollision : ℝ := collision F ((toCollision F S).run A ())
/-- The terms on ML-KEM, if at most n r requests to reshare name committee r. Each member of r gets at most n r capsules, and
each of these places pays IND-CCA, the rate of failure, and the chance that its capsule is opened before it is made. The
last term pays for two equal capsules. -/
def advKem (δ γ : ℝ) (n : L.Place → ℕ) : ℝ := let N : ℝ := 256 * ∑ r, n r
  ∑ s : Seat L with s.2.val < L.n s.1, ∑ j ∈ range (n s.1), (|kem.cca ((toCca F s j).run (caller F S A))| + δ + N * γ) + N ^ 2 * γ
/-- Marks the calls of oracles, and the requests to reshare from or to committee r. -/
abbrev isOracle : Call F S → Bool := onBelow (onBelow Move.isOracle)
abbrev isRequest (r : L.Place) : Call F S → Bool := onBelow (onBelow fun | .step _ _ x => r ∈ told x | _ => false)
/-- A makes at most qH oracle calls, those of the PRF among them, and at most M other moves. At most n r of these are requests
that name committee r, counted at each machine, also if the game or the machine refuses them. -/
def Bounded (qH M : ℕ) (n : L.Place → ℕ) : Prop :=
  ∀ x, Law.Calls (isOracle F) (A x) qH ∧ Law.Calls (!isOracle F ·) (A x) M ∧ ∀ r, Law.Calls (isRequest F r) (A x) (n r)
/-- Each threshold is at least 1 and at most the size, which is at most 128. -/
def Sized (L : Line) : Prop := ∀ r, 0 < L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128
variable (D : Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
/-- The bound for the count that rel chooses, where table gives the two terms on the table. -/
def limit (rel : Bool) (ε δ γ : ℝ) (qH M : ℕ) (n : L.Place → ℕ) : ℝ := let B := central F A
  bound (Adaptive.calls qH M) ε (advCollision F A + advKem F A δ γ n + 3 * Adaptive.calls qH M / 2 ^ 257)
    (table rel B + Adaptive.After.advGenerator rel D B + Adaptive.After.advLock rel D B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D B)
/-- The five counts, under the premise Correct on the evaluator and two rates of the KEM. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) ε δ γ qH M n,
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Bounded F A qH M n →
  forge F S .opened A ≤ limit F A D table false ε δ γ qH M n ∧ forge F S .answered A ≤ limit F A D table true ε δ γ qH M n ∧
  forgeBy F S Answered A ≤ limit F A D table true ε δ γ qH M n ∧ forgeBy F S Opens A ≤ limit F A D table true ε δ γ qH M n ∧
  forgeBy F S Clear A ≤ limit F A D table true (2 * ε) δ γ qH M n
/-- The bounds across resharing, after a dealer whose output is altered. -/
def Altered : Prop := Bounds Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct
/-- The bounds across resharing, after the ideal key generation. -/
def AfterIdeal : Prop := Bounds Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Reshare.Moves
