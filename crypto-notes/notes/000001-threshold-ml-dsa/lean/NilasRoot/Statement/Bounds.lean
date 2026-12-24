import NilasRoot.Statement.Families
import NilasRoot.Statement.Thresholds
import Common.Ladder.Statement.StockRules
import Common.Ladder.Statement.Published
/-! # The sum against quantum adversaries, at a stock root and Nilas

`Lifts` takes a bound under the rules on oracles for each part. One ML-DSA-65 signer and Nilas have such bounds, and
`QuantumSum` states the sum. Its limits:
- At the shadow of a quantum adversary each term is the advantage of a classical program that reads an oracle at all inputs
  of a layer. That these solvers are quantum programs is a further step: `Reductions` leaves the other part's oracles
  private, and the claims on the solvers of each part take attackers of that part's own game. No claim on the model lifts the root's solvers or Nilas's.
- SelfTargetMSIS is the form with two calls of `H`. The step to the published form (`Common.Ladder.Main.oneOracle`,
  `Quantum.Lift.oneOracle`) is not joined.
- The root is one signer on ideal draws, with a uniform matrix and any bound `L` on its passes. The step to the standard's key
  generation and hedged signer (`Fips204.Main.derivedBack`, `derivedBackQuantum`) is not joined. It pays a search for a 256-bit
  seed, as Rime's bound does, so the small terms below do not compare with Rime's. Deterministic signing is outside.
- No claim gives a threshold root a bound in the shape that `Lifts` takes.
- No figure is proved. -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder

/-- One ML-DSA-65 signer with at most `L` passes, as a root beside the oracles `Z₀`. -/
abbrev stockRoot (Z₀ : Oracles) (L : ℕ) := Root.single (O := sharedH.sum Z₀) ((World.romWith Z₀.ν).mldsa false Stock.key L 55)
/-- The bound for a forger `B` that asks for at most `qs` signatures: MLWE and SelfTargetMSIS at the key-only forger, the small
terms of `stockBound`, and `2^-395` for an irregular matrix. -/
def stockSide (Z₀ : Oracles) (L qs : ℕ) (B : (stockRoot Z₀ L).logged.Adversary (Unit × Bytes × Sig)) (v : Rules) : ℝ :=
  let W := World.romWith Z₀.ν
  let F := toKeyOnly Z₀.ν L (highOnly fun pk => Prod.snd <$> B pk)
  stockBound v.toGains L qs (W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)) + 1 / 2 ^ 395
/-- A stock root is forged no more often than MLWE and SelfTargetMSIS allow. For a forger with more than `qs` requests the claim
says nothing. -/
def StockBound : Prop := ∀ (Z₀ : Oracles) [∀ z, Countable (Z₀.V z)] (L qs : ℕ),
  (stockRoot Z₀ L).Bound fun B v => if Sends Sum.isLeft B qs then stockSide Z₀ L qs B v else 1
/-- Nilas as the certified scheme has the bound of `Nilas.BoundRules`, also with approvers for lists of any threshold. `Wd` holds the
widths, `eS` the sampler's excess and `μ` the mass of a point. There are `n` identity keys, whose algorithms call `H` at most `qI`
times. The claim says nothing unless the adversary keeps to `qS` moves, `U` Offers and `w` signatures on every branch, also on
branches of chance 0, which is more than `Lifts` asks. -/
def NilasBound : Prop := ∀ (P : Nilas.Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (Wd : ShortLived.Widths)
  (eS μ : ℝ) (n qS U w qI : ℕ), (Nilas.signer P).Fit Wd eS μ → Nilas.Bounded I qI →
  let x (B : (nilasLeaf P I n).Adversary (Vouched I × Signed)) (v : Rules) := if Nilas.Moves P I (asNilas P I B) qS U w then
    Nilas.rulesSide P I Wd eS μ n qS U w qI (asNilas P I B) v else 1
  (nilasLeaf P I n).Bound x ∧ (mixedLeaf P I n).Bound x
/-- **The sum.** For a quantum adversary with `q` calls in `d` layers, `h` classical calls, and on every branch at most `N` moves, `U`
Offers and `w` signatures, Nilas under a stock root is broken with at most the sum of the two bounds. -/
def QuantumSum : Prop := ∀ (Z₀ : Oracles) [∀ z, Countable (Z₀.V z)] (P : Nilas.Params) (I : SigScheme Bytes fun _ => Out)
  [Inhabited I.Sig] (Wd : ShortLived.Widths) (eS μ : ℝ) (n L qI : ℕ) holds, (∀ pk m s, NoDraw (I.verify pk m s)) →
  (Nilas.signer P).Fit Wd eS μ → Nilas.Bounded I qI → let Y := nilasUnder P I n Z₀ (stockRoot Z₀ L) holds
  ∀ (A : Quantum.Attacker Y.game.I _ (Two Y.all.V Y.game.R) (Output Y × Y.leaf.Cert)) q d h N U w,
    A.Caps Sum.isLeft 1 q d h →
    (∀ i, (A.shadow i).Calls Sum.isRight N ∧ (A.shadow i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
      Leaves (·.1.signed.sigs.length ≤ w) (A.shadow i)) →
    let v (own : ℕ) := (Rules.quantum q d h).under (max · 1) ((own + (1 + P.T * qI)) * (N + 2))
    Y.broken A.shadow ≤ stockSide Z₀ L N ((toRoot Y Prod.fst).run A.shadow) (v ((n + 1) * qI + P.T + 5)) +
      Nilas.rulesSide P I Wd eS μ n N U w qI (asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A.shadow)) (v (2 * L + 4))
/-- The premises on the certified scheme hold at each printed row with stock identity keys. -/
def RowsMeet : Prop := ∀ r ∈ ShortLived.rows, ∀ T L : ℕ, (∀ pk m s, NoDraw ((Nilas.stock L).verify pk m s)) ∧
  (Nilas.signer (Nilas.rowParams r T)).Fit r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ Nilas.Bounded (Nilas.stock L) (2 * L + 4)
end NilasRoot
