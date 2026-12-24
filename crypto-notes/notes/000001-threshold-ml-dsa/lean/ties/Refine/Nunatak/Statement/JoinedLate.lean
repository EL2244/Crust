import Refine.Nunatak.Statement.JoinedBound
import Nunatak.Whole.Late.Statement
/-!
# From key generation over the design's own links to a signature, by instances

The game, the premises and the limits are those of Statement.JoinedBound. That file pays each term once for each pair of instances
that the adversary may name. Here the model's game is bounded by Nunatak.Whole.Late, whose forger for one instance of
party c + 1 (atRun) waits until a check names its partner. So the terms of stock ML-DSA-65, of MLWE, of signing and of the engine
are paid once for each run of party c + 1 among the pairs in J, at most n₁ times, and those of key generation once for each pair.
SecureLate leaves the chance of a forged MAC of signing as a term, which Statement.JoinedLateLink bounds in the same way. The count
is over the instances of party c + 1 alone, so a target that is fixed at party c + 2 pays n₁ terms. The named key serves fewer than
2^20 calls (Short). Of the 31 PRF terms of a pair, 3 are for KMAC and 28 for the links' MAC. AtKmac fixes neither that MAC, nor the
digest, nor the MAC of signing, and Witness/KeygenPublic meets it at the design's hashes under unproved premises.

**Sizes**, at the counts of Statement.JoinedBound, so for N = 2^26 terms of signing, where the cap on calls allows under 2^18
signatures, and for all pairs of
n₁ = 2^20 runs. By hand, the terms that are numbers sum to 2^-143, 2^-79 and 2^-15 at 2^64, 2^128 and 2^192 calls, led by those of key
generation, and ML-KEM's failure, at 2^-174.8 a pair, adds 2^-134.8. The other prices are heuristics, with the advantage linear in
the work, at 2^128 calls (Witness/Late). The stock term loses 20 bits and MLWE 47.6 or 48. Each of their solvers runs the simulator,
at a factor of up to about 2^35. **At the solvers' work the bound passes 1**: at 181 bits the terms of MLWE exceed 2^9 for one instance, and the
stock terms alone give 4, or 2^7 in the strong game, which rests on MSIS at 176 bits. At the forger's work alone, which no written
solver has, and with MLWE at the masks' own distribution, estimated at 257 bits, these terms stay under 2^-32 in the ordinary game. At the solvers' work
of 2^157 bytes (Statement.JoinedKmac) the 31 n₁² PRF terms give 2^-54, and IND-CCA of ML-KEM 2^-55 at 252 bits. The bound for Theorems 1 to 3 together in
proofs/nunatak.md bears no opened run, and pays n₁² on ML-KEM and on repeated strings alone and the engine's error once. Statement.JoinedReads counts the
queries of the
PRF solvers.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Finset
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open _root_.Nunatak.Whole (corrupt engineLoss)
open _root_.Nunatak.Whole.Bound (pairs)
open _root_.Nunatak.Whole.Late (firsts)
open Refine.Nunatak.Keygen (expandA)
open Refine.Nunatak.Keygen.Game (padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (crateCode)
open scoped BigOperators

variable {B : Keygen.Hashes} (C : Keygen.Linked.Outside B) (D : Whole.Outside) (c : Party) (keys : Identity)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
open _root_.Nunatak.Engine _root_.Nunatak.Whole.Bytes in
/-- The bounds in the ordinary and the strong game at KMAC: the terms of signing and of the engine for each run of party c + 1 among
the pairs in J of the first n₁ runs, the terms of key generation for each such pair, the terms for the binding twice, and a last term. -/
def LateBounds (J : Set ℕ) (A : Adversary B) (n₁ n d r m b o P : ℕ) (last : ℝ) : Prop :=
  letI := EarlyRule.specified
  let W : Common.World := .plain H expandA
  let (F, N, X, dg) := (kmacJoint B, 64 * m, toBound c D.O.mac A, byFunction (Keygen.Bound.digest B keys))
  let B' (j : ℕ) := toOnline W (corrupt c) (sim W (corrupt c) (Wire.seeds D.Fw) (Wire.toLink (corrupt c) (crateCode h) D.Fw
    (Nunatak.Whole.Late.atRun c (Keygen.Game.code g) (padName B) (linkMac B) F expandA dg H j X)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256) + engineLoss gfField (Whole.budget m b o) (2 * b) o
  let keygen (strong : Bool) := ∑ k ∈ pairs J n₁, oneKey c g d r
      (oneRun c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F expandA H (crateCode h) strong 0
        (Nunatak.Whole.Late.onPair c (Keygen.Game.code g) (padName B) (linkMac B) F expandA dg k X)) +
    2 * binding c keys F g n (forging D c e e' h strong A)
  chance C D c keys J false A ≤ ∑ j ∈ firsts J n₁, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) + rare) +
      keygen false + last ∧
  chance C D c keys J true A ≤ ∑ j ∈ firsts J n₁, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare) +
      keygen true + last
/-- **The bounds by instances**, with the chance of a forged MAC of signing as the last term. -/
def SecureLate : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (J : Set ℕ) (A : Adversary B)
  (n₁ n d r m b o P : ℕ), AtKmac B D e e' → Keyed keys → A.Short → A.Makes n₁ n d r m b o → 6 ≤ P →
  LateBounds C D c keys e e' h g J A n₁ n d r m b o P (model c keys (kmacJoint B) g (Counts c J) (forged D c e e' h A))

end Refine.Nunatak.Joined.Bound
