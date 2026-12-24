import Rime.Statement
import Rime.BoundSessions.Statement.Identity
import Rime.BoundSessions.Statement.LateKeys
import Rime.BoundSessions.Statement.EndRows
import Rime.BoundSessions.Statement.ForgerRows
/-! # Rime with bound sessions: the statement

The option of bound sessions adds tags and gates to signing and locks to round 4 of key generation. This file states the
claim of Rime/Statement.lean for the game with this option (Rime/BoundSessions/Model/Game.lean). The premises, the caps,
the problems, the text of each bound, its values and its limits are those of that file. Its clauses Figures and Ties do not
read the game, but for the tie of the late distinguisher, and are not stated again. Each move gives at most one message of
the inner game, so a forger of an identity key asks for at most Q_m + 6 signatures. The reductions are those of
Rime/BoundSessions/Statement/Reductions.lean. They run key generation with locks, and one more layer makes the tags and
gates. So the claim says that the option keeps unforgeability. It does not say that the option protects a signer whose
state is copied or whose fresh bytes repeat, since the game has neither. -/
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Common
open Rime.Model (Counts Output setting)
open Model (Face Player signer both code chance)
open Statement
variable {ρ : Row} {W : World ρ.n}

/-- The two random oracles of Rime/Statement.lean, with the inputs of this option. -/
abbrev shakes (w : Encoding.Wire (setting ρ W)) : Face (signer ρ W) := both (code w)
/-- An adversary gets the honest parties' identity keys, calls the two oracles and makes moves. -/
abbrev Adversary (w : Encoding.Wire (setting ρ W)) := Player (shakes w) (Output ρ W)
/-- The probability that A forges in the game with bound sessions. The wins and the counts are those of the plain game. -/
def forgeChance (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (weak : Bool) (A : Adversary w) : ℝ :=
  chance checks (shakes w) k fewest weak A
/-- A makes at most qM moves on each path. -/
def Moves {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qM : ℕ) : Prop := Sends Sum.isLeft A qM
/-- A makes at most qH calls of the two oracles on each path. -/
def Calls {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qH : ℕ) : Prop := ∀ keys, Law.Calls Sum.isLeft (A keys) qH

/-! ## The bound with numbers, for classical adversaries -/
section
variable (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
/-- End, for run r. The simulator makes at most 480 tries for one attempt. -/
def endTerm (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  min (stmsisAdv (selfTargetSolver 480 U i r B) ^ power)
    (nmaAdv (keyOnlyForger 480 U i r B) ^ power + stockMlweAdv (keyOnlyForger 480 U i r B) ^ power + ε)
/-- The terms of run r: N² Q_run terms of ML-KEM, one term of F for each honest party's own key, each pair key of two honest parties and the key of the hidden piece, and the
lattice terms. -/
def runTerms (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + 10) * ε
    + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisherLate weak U i r j l B)
    + ∑ κ : Rime.Keygen.HiddenKey (setting ρ W), prfAdv W.prf (prfDistinguisher weak U i r κ B)
    + (151 / 100 * mlweAdv ρ.dist.exact (mlweDistinguisher 480 weak U i r B) ^ power
        + endFactor ρ weak * endTerm U i r B ε + ε) / Core.passRate (setting ρ W)
/-- The terms for the party h of the world, with id for the identity keys. -/
def partyTerms (B : Inner ρ W) (ε id : ℝ) : ℝ :=
  (85 + W.qRun / 2 ^ 15) * ε + id + ∑ r ∈ range W.qG, runTerms weak U i r B ε
end
/-- ID. The two forgers of each key are in Rime/BoundSessions/Statement/Identity.lean. They run as identityForger and
identityForgerHeads do, but draw rnd afresh, read the other draws under a run value from a private table and send each message alone. A forger with no forgery returns the signature d
on a string that is no formatted message. -/
def identityTerms (δ : ℝ) (d : W.identity.Sig) (B : Inner ρ W) (ε : ℝ) (qM : ℕ) : ℝ :=
  ∑ l : Rime.Keygen.HonestParty (setting ρ W), (identityAdv W.identity (Model.Identity.hedgedForger l d B) +
    identityAdv W.identity (Model.Identity.hedgedForgerHeads l d B)) + 2 * ρ.n * ((2 * qM + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
/-- The terms for the identity keys in the game with named rnd, which need no δ. -/
def namedRndTerms (B : Inner ρ W) : ℝ := ∑ l : Rime.Keygen.HonestParty (setting ρ W),
  (namedRndAdv W.identity (identityForger l B) + namedRndAdv W.identity (identityForgerHeads l B))
/-- The adversary as an adversary of the proof's inner game, in its own world. -/
def direct {w : Encoding.Wire (setting ρ W)} (A : Adversary w) : Inner ρ W :=
  (Wide.toWide (code w)).run ((Model.toBoth (code w)).run ((Model.down ρ W _).run A))

/-- **Unforgeability with numbers, for classical adversaries.** The first bound is the sum over the honest parties. The
second counts the runs of the fixed honest party h and has no such sum. -/
def Numbers : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ d, Premises (W := W) U i w k → Capped W → GivesUp W δ →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Rime.Model.counting W h) weak U i (inner h A) ε
      (identityTerms (W := Rime.Model.counting W h) δ d (inner h A) ε qM) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (identityTerms δ d (direct A) ε qM)

/-- The same bounds, with the identity keys in the game with named rnd. -/
def NumbersNamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Rime.Model.counting W h) weak U i (inner h A) ε
      (namedRndTerms (W := Rime.Model.counting W h) (inner h A)) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (namedRndTerms (direct A))

/-! ## The bound for any gains, and quantum adversaries -/
/-- The right side at the gains v, for the proof's free choices y: two Rényi orders and the cap on tries. -/
def exactBound {w : Encoding.Wire (setting ρ W)} (δ : ℝ) (d : W.identity.Sig) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (y : Rime.Bound.Choice) (weak : Bool)
    (A : Adversary w) (v : Gains) (qM : ℕ) : ℝ := Model.Identity.onFewest δ d U i y weak A v qM

/-- **Unforgeability for classical adversaries**, at all counts up to 2^256 runs. -/
def ClassicalBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Rime.Bound.Choice, y.Ok → ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM →
    forgeChance w k True weak A ≤ exactBound δ s U i y weak A (Gains.counted qH) qM

/-- **Unforgeability for quantum adversaries.** The adversary calls both oracles in superposition and sends classical
moves. Its chance in the game is that of its shadow (Quantum/Statement/Model.lean). The advantages on the right are
those of the reductions run around it, so SelfTargetMSIS and key-only forgery are read with the hash in superposition.
This bound has no form with numbers. -/
def QuantumBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Rime.Bound.Choice, y.Ok → ∀ weak (F : Model.QuantumAdversary (shakes w)) q d c qM, F.Caps Sum.isLeft 1 q d c →
    Moves F.shadow qM → forgeChance w k True weak F.shadow ≤
      exactBound δ s U i y weak F.shadow (Gains.quantum q d c) qM

/-- The distinguisher that draws keys late has the advantage of the one in the exact bound. Ties of Rime/Statement.lean
joins the other terms to the problems. -/
def LateTie : Prop := ∀ (ρ : Row) (W : World ρ.n) weak U i r j l (B : Inner ρ W),
  Rime.cca W.kem (kemDistinguisher weak U i r j l B) = ccaAdv W.kem (kemDistinguisherLate weak U i r j l B)
/-- What gives the quantum bound its meaning, as in Rime/Statement.lean: the game answers an oracle call by one call, the
layers make a quantum adversary with a named tree, and each reduction is a quantum program around it with counted calls.
Forgers gives the rows of the hedged forgers on all faces, with their premise met at this signer and their requests
counted, and DecapsLate counts the decapsulations under one key. -/
def Solvers : Prop := Model.Host ∧ Model.Lifts ∧ Wide.Lifts ∧ Wide.Rows ∧ Wide.EndRows ∧ Model.Identity.Forgers ∧ LateRows ∧
  Costs.DecapsLate

/-- Rime's claim with bound sessions, under static corruption. -/
def Claim : Prop := Numbers ∧ NumbersNamedRnd ∧ ClassicalBound ∧ QuantumBound ∧ LateTie ∧ Solvers
end Rime.BoundSessions
