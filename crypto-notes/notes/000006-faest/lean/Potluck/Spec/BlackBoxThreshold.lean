import Potluck.Spec.BlackBox
import Potluck.Spec.BlackBoxPred
import Potluck.Spec.StaticStatement
import Potluck.Spec.Sanity
/-!
# The threshold protocol from ordinary unforgeability of FAEST′ and AES as a PRP

This composes the threshold theorems with `BlackBox.lean` and `BlackBoxPred.lean`. Of the hashes of FAEST′, only
`H₂⁰`, `H₂³`, `H₃` and `H₇` are random, and the box calls none of them. Key generation and the box are ideal
(`Rep3.E2E.FromOrdinary` has the three-party MPC in their place), forgers are classical, and a forgery counts only under single use.

The bound is not tight. `N` counts refused and aborted calls too, and there are `N · nMarked` distinguishers, each of which
makes `N + 1` presignatures, so for `λ = 128` we estimate that it says nothing beyond about `N = 2^52`. The reductions are
efficient only if `H` is (and `E.code`, in the static game), and not all of their hash calls are counted.
The propositions are proved in `Potluck/BlackBox/Threshold.lean`.
-/
namespace Faest
open Prog hiding pure bind
open BlackBox

/-- The bound for a forger `B` with presignatures and `q` hash queries. -/
def BlackBox.bound (C : Ctx) (H : Query → C.Ans) (N : Nat) [NeZero N] (strong det : Bool) (B : C.PreForger)
    (q : Tag → Nat) (η : Rat) : Rat :=
  probMixed H (rmaGame C strong det N (forger C N strong B))
    + predBound C H N (predictor C N strong B) (q .H23 + N + 1) η + epsMove C q N

/-- A collision among `n` message digests. -/
def BlackBox.epsDigest (C : Ctx) (n : Nat) : Rat := (n : Rat) * n / 2 ^ (2 * C.P.lam)

/-- Adaptive corruption, with the signers' PRF as a further random oracle. -/
def ThresholdFromOrdinary : Prop := ForAllGroups fun G A q =>
  G.C.TablesOK → G.C.WtreeInjective → ∀ H strong det (N : Nat) [NeZero N] (η : Rat), q.sign + q.presign ≤ N → 0 ≤ η →
    probMixed H (G.game strong A) ≤ bound G.C H N strong det (G.reduction A) (Group.qReduction q) η
      + epsDigest G.C (Group.qReduction q .H20 + q.sign + 3) + G.epsThreshold q

/-- Static corruption, with any fixed PRF `F`. The difference in brackets is the advantage against `F`, over many keys, of a
distinguisher with four random oracles. `F` cannot call them, so the distinguisher could sample them itself. -/
def StaticFromOrdinary : Prop := Static.ForAllSetups fun G E A q =>
  G.C.TablesOK → G.C.WtreeInjective → ∀ H F strong det (N : Nat) [NeZero N] (η : Rat), q.sign + q.presign ≤ N → 0 ≤ η →
    let D := Static.experiment E strong A
    probMixed H (Static.game E F strong A) ≤ bound G.C H N strong det (Static.reduction E A) (Static.qReduction q) η
      + epsDigest G.C (Static.qReduction q .H20 + q.sign + 3)
      + (probMixed H (Static.withPrf F D) - probMixed H (Static.withRandom D))
      + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam

/-! ## A random-message attack is a chosen-message attack -/

def BlackBox.askRandom (C : Ctx) : Prog C.WSig (Bits × Option (Signature C.P)) := do
  let m ← bits (2 * C.P.lam)
  let σ : Option Bits ← ask (S := C.WSig) (.sign (toBits m))
  pure (toBits m, σ.map (Signature.read C.P))

def BlackBox.asCma (C : Ctx) {N : Nat} (B : RmaForger C N) : C.WForger := fun pk => do
  (B pk (← vec (askRandom C) N)).lift (S := C.O) fun q => ask (S := C.WSig) (.ro q)

/-- `rmaGame` is the textbook EUF-CMA or SUF-CMA game for the forger `asCma B`, which asks for `N` signatures. -/
def RandomIsChosen : Prop := ∀ (C : Ctx) strong det N (B : RmaForger C N),
  rmaGame C strong det N B = Checks.cmaGame C strong det (asCma C B) ∧ ∀ pk, (asCma C B pk).AtMost Ctx.WQ.isSign N

end Faest
