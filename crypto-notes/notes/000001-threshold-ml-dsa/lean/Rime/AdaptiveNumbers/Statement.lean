import Rime.Statement
import Rime.Proof.AdaptiveClaims
/-! # Rime under adaptive corruption: the bound with numbers

The game is that of Rime/Model/AdaptiveGame.lean, on SHAKE256 and SHAKE128 as in Rime/Statement.lean, for classical adversaries
and fewer than T corruptions with no erasure. The bound is a sum over guesses. A guess is a set of parties and a party h outside it. For
each guess the reduction runs honest code for the guessed set and plays the static game, and the terms are those of the static bound with
numbers, with one more hash call in the unit:

  ε = ((T + 2) Q_h + 2^35 (Q_m + 1) + 2^86) / 2^256.

Corruptions count as moves. The solvers differ from those of Rime/Statement/Reductions.lean in one point. The guess reads whole streams, so the layers that
answer SHAKE128 stand above the others, and the lattice problems are read below an adversary that takes ExpandA as one random function of ρ.
The number of guesses is at most 80, and it is 30 for the weak win and 55 for the released win at 3 of 5. If the runs of a fixed party are counted, it is
6 and 11 there, and an adversary that corrupts this party does not win. The premises, the caps and the other limits are those of Rime/Statement.lean. -/
noncomputable section
namespace Rime.AdaptiveNumbers
open Classical Finset Function Common
open Model (Counts Output setting signer recast)
open Model.Adaptive (Guess pairs)
variable {ρ : Row} {W : World ρ.n}

/-- An adversary calls the two oracles, makes moves and corrupts parties. -/
abbrev Adversary (w : Encoding.Wire (setting ρ W)) := Model.Adaptive.Player (shakes w) (Output ρ W)
/-- The probability that A forges with fewer than T corruptions. The two wins and the two readings of Q_g are those of the game's file. -/
def forgeChance (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (weak : Bool) (A : Adversary w) : ℝ :=
  Model.Adaptive.chance (shakes w) checks ρ.t k fewest weak A
/-- The unit ε. -/
def unit (ρ : Row) (qH qM : ℕ) : ℝ := (((ρ.t + 2) * qH + 2 ^ 35 * (qM + 1) + 2 ^ 86 : ℕ) : ℝ) / 2 ^ 256

/-! ## The reductions -/
/-- An adversary of the proof's inner game, with one random oracle for each use of SHAKE256 and one for ExpandA. -/
abbrev Typed (ρ : Row) (W : World ρ.n) := Rime.Attacker (signer ρ W)
/-- A under the guess cs, as an adversary of the inner game in the world whose corrupt set and counted party are those of cs. -/
def guessed {w : Encoding.Wire (setting ρ W)} (cs : Guess ρ) (A : Adversary w) : Typed ρ (recast W cs) :=
  Shake.typedOf ((Model.Adaptive.cutStreams w).reduce checks cs A)
section
variable (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
/-- Key generation around run r of the party h, as runStage of Rime/Statement/Reductions.lean. -/
def runStage (r : ℕ) (B : Typed ρ W) := (Keygen.upper U i (signer ρ W) r).run B
/-- Signing by simulation in run r, as boxStage there. -/
def boxStage (r : ℕ) (B : Typed ρ W) :=
  (Core.Many.toIdeal U).run ((Share.toSums U).run ((Keygen.toDealt (signer ρ W) U i r).run B))
def kemDistinguisher (r j : ℕ) (l : Fin W.qRun) (B : Typed ρ W) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j l).run ((Keygen.toKem (signer ρ W) (Model.claim weak) U i).run (runStage U i r B))
def prfDistinguisher (r : ℕ) (κ : Keygen.HiddenKey (setting ρ W)) (B : Typed ρ W) :=
  (toKey (setting ρ W).W.prf κ).run ((Keygen.toPrf (signer ρ W) (Model.claim weak) U i).run (runStage U i r B)) ()
def mlweDistinguisher (r : ℕ) (B : Typed ρ W) := (Core.toKey (frame ρ W 480) (.claim weak)).run (boxStage U i r B)
def selfTargetSolver (r : ℕ) (B : Typed ρ W) := (Core.toSis (frame ρ W 480)).run (boxStage U i r B)
def keyOnlyForger (r : ℕ) (B : Typed ρ W) := rename ((Core.toMu (frame ρ W 480)).run (boxStage U i r B))
/-- The two forgers of the identity key of l under EUF-CMA, as in identityTerms of Rime/Statement.lean. -/
def identityForger (heads : Bool) (l : Keygen.HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Typed ρ W) :=
  Identity.forger (signer ρ W) l d (if heads then (Whole.toRec (signer ρ W)).run B else B)

/-! ## The terms of one guess -/
def endTerm (r : ℕ) (B : Typed ρ W) (ε : ℝ) : ℝ :=
  min (stmsisAdv (selfTargetSolver U i r B) ^ power)
    (nmaAdv (keyOnlyForger U i r B) ^ power + stockMlweAdv (keyOnlyForger U i r B) ^ power + ε)
def runTerms (r : ℕ) (B : Typed ρ W) (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + 10) * ε
    + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher weak U i r j l B)
    + ∑ κ : Keygen.HiddenKey (setting ρ W), prfAdv W.prf (prfDistinguisher weak U i r κ B)
    + (151 / 100 * mlweAdv ρ.dist.exact (mlweDistinguisher weak U i r B) ^ power
        + endFactor ρ weak * endTerm U i r B ε + ε) / Core.passRate (setting ρ W)
def guessTerms (δ : ℝ) (d : W.identity.Sig) (B : Typed ρ W) (ε : ℝ) (qM : ℕ) : ℝ :=
  (85 + W.qRun / 2 ^ 15) * ε
    + (∑ l, (identityAdv W.identity (identityForger false l d B) + identityAdv W.identity (identityForger true l d B))
        + 2 * ρ.n * ((2 * qM + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε))
    + ∑ r ∈ range W.qG, runTerms weak U i r B ε
/-- The same terms with the identity keys in the game with named rnd, as in namedRndTerms of Rime/Statement.lean. -/
def namedTerms (B : Typed ρ W) (ε : ℝ) : ℝ :=
  (85 + W.qRun / 2 ^ 15) * ε
    + ∑ l, (namedRndAdv W.identity ((toSigner W.identity l).run ((Keygen.Shell.toEuf (signer ρ W)).run B)) +
        namedRndAdv W.identity ((toSigner W.identity l).run ((Keygen.Shell.toEuf (signer ρ W)).run ((Whole.toRec (signer ρ W)).run B))))
    + ∑ r ∈ range W.qG, runTerms weak U i r B ε
end

/-! ## The claims -/
/-- P holds at each row and world within the caps, with a set U and a dealer i that meet the static premises for each guess, and for each
adversary with qH hash calls and qM moves. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (_ : Counts) (_ : ℝ) (_ : W.identity.Sig) (_ : Prop) (_ : Bool)
    (_ : ∀ cs : Guess ρ, PieceSet (setting ρ (recast W cs))) (_ : Guess ρ → Fin ρ.n) (_ : Adversary w) (_ _ : ℕ), Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) w k δ d fewest weak U i, Capped W → GivesUp W δ →
    (∀ cs ∈ pairs W ρ.t fewest weak, Premises (W := recast W cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs w) k) →
    ∀ (A : Adversary w) qH qM, (∀ keys, Law.Calls Sum.isLeft (A keys) qH) → Sends Sum.isLeft A qM →
      P ρ W w k δ d fewest weak U i A qH qM

/-- **Unforgeability with numbers, under adaptive corruption.** -/
def Numbers : Prop := Each fun ρ W w k δ d fewest weak U i A qH qM =>
  forgeChance w k fewest weak A ≤ ∑ cs ∈ pairs W ρ.t fewest weak,
    guessTerms (W := recast W cs) weak (U cs) (i cs) δ d (guessed cs A) (unit ρ qH qM) qM

/-- The same with named rnd, and with no premise on giving up. -/
def NumbersNamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) w k fewest weak (U : ∀ cs : Guess ρ, PieceSet (setting ρ (recast W cs))) (i : Guess ρ → Fin ρ.n),
  Capped W → (∀ cs ∈ pairs W ρ.t fewest weak, Premises (W := recast W cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs w) k) →
  ∀ (A : Adversary w) qH qM, (∀ keys, Law.Calls Sum.isLeft (A keys) qH) → Sends Sum.isLeft A qM → forgeChance w k fewest weak A ≤
    ∑ cs ∈ pairs W ρ.t fewest weak, namedTerms (W := recast W cs) weak (U cs) (i cs) (guessed cs A) (unit ρ qH qM)

/-- The number of guesses, if some honest party is counted (fewest) or a fixed one. -/
def factor (n t : ℕ) (fewest weak : Bool) : ℕ :=
  ∑ f ∈ range t, if weak → f = t - 1 then (if fewest then n.choose f * (n - f) else (n - 1).choose f) else 0
/-- The sum has factor terms: at most 80, and 30, 55, 6 and 11 at 3 of 5. -/
def Factors : Prop := (∀ ρ ∈ allowed, ∀ (W : World ρ.n) (fewest weak : Bool),
    #(pairs W ρ.t fewest weak) = factor ρ.n ρ.t fewest weak ∧ factor ρ.n ρ.t fewest weak ≤ 80) ∧
  factor 5 3 true true = 30 ∧ factor 5 3 true false = 55 ∧ factor 5 3 false true = 6 ∧ factor 5 3 false false = 11

/-- Below B, the solvers of MLWE have advantage at most x, those of SelfTargetMSIS at most y, and all others at most a. -/
structure Hard (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (d : W.identity.Sig) (B : Typed ρ W) (x y a : ℝ) : Prop where
  (mlwe : ∀ r, mlweAdv ρ.dist.exact (mlweDistinguisher weak U i r B) ≤ x) (target : ∀ r, stmsisAdv (selfTargetSolver U i r B) ≤ y)
  (kem : ∀ r j l, ccaAdv W.kem (kemDistinguisher weak U i r j l B) ≤ a) (prf : ∀ r κ, prfAdv W.prf (prfDistinguisher weak U i r κ B) ≤ a)
  (identity : ∀ b l, identityAdv W.identity (identityForger b l d B) ≤ a)
/-- The terms of one guess at such bounds, where p_pass is 1. -/
def written (ρ : Row) (weak : Bool) (qG qRun qM : ℕ) (ε δ x y a : ℝ) : ℝ :=
  (85 + qRun / 2 ^ 15) * ε + 2 * ρ.n * (a + (2 * qM + 4) * δ + (1 + qRun / 2 ^ 22) * ε) +
    qG * ((1001 / 1000 * qRun + 11) * ε + (ρ.n ^ 2 * (qRun + 1) + ρ.n + 1) * a + 151 / 100 * x ^ power + endFactor ρ weak * y ^ power)
/-- **The factor written out**, at the rows with stock pieces or T < N. -/
def Written : Prop := Each fun ρ W w k δ d fewest weak U i A qH qM => ρ.dist = .uniform ∨ ρ.t < ρ.n → ∀ x y a,
  (∀ cs ∈ pairs W ρ.t fewest weak, Hard (W := recast W cs) weak (U cs) (i cs) d (guessed cs A) x y a) →
  forgeChance w k fewest weak A ≤ factor ρ.n ρ.t (decide fewest) weak * written ρ weak W.qG W.qRun qM (unit ρ qH qM) δ x y a
/-- The value at Q_h = 2^128, Q_m = 2^93 and δ = 2^-240, for g counted runs and r in all. -/
def value (ρ : Row) (fewest weak : Bool) (g r : ℕ) (x y a : ℝ) : ℝ :=
  factor ρ.n ρ.t fewest weak * written ρ weak g r (2 ^ 93) (unit ρ (2 ^ 128) (2 ^ 93)) (1 / 2 ^ 240) x y a
/-- **The value as a remainder and three factors,** at each row and for both wins and both readings: at one counted run and five in all, and at
2^24 runs on both counts. -/
def Values : Prop := ∀ ρ ∈ allowed, ∀ fewest weak (x y a : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ a →
  value ρ fewest weak 1 5 x y a ≤ 1 / 2 ^ 111 + 2 ^ 7 * x ^ power + 2 ^ 9 * y ^ power + 2 ^ 14 * a ∧
  value ρ fewest weak (2 ^ 24) (2 ^ 24) x y a ≤ 1 / 2 ^ 70 + 2 ^ 31 * x ^ power + 2 ^ 33 * y ^ power + 2 ^ 59 * a
/-- The bounds l on the lattice advantages and a on the others leave room for two searches of 2^128 steps. One fixes a challenge, varies the
response and hashes until the challenge comes out, at two calls a try. The other tries keys of 256 bits. No claim plays these searches. -/
def Searched (l a : ℝ) : Prop := 2 ^ 127 / #Common.Ball ≤ l ∧ 2 ^ 128 / 2 ^ 256 ≤ a
/-- At bounds that leave this room, the value is under 2^-b at one counted run and under 2^-c at 2^24 runs. -/
def Reads (l a : ℝ) (b c : ℕ) : Prop := Searched l a ∧ ∀ ρ ∈ allowed, ∀ fewest weak,
  value ρ fewest weak 1 5 l l a ≤ 1 / 2 ^ b ∧ value ρ fewest weak (2 ^ 24) (2 ^ 24) l l a ≤ 1 / 2 ^ c
/-- **Two readings,** with 2^-116 for the fixed functions, which also leaves room for advice about F (proofs/counted-reductions.md, limit 2). The first is
near the chance of the search for a challenge, and 2^-99 leaves no room for it. The second takes advantage as work over price, at the estimates 2^181 and
2^250 of the model Core (security/margins.md) and at work 2^134, which covers the adversary's calls and 2^40 calls of the solver for each move. -/
def Readings : Prop := Reads (1 / 2 ^ 97) (1 / 2 ^ 116) 87 56 ∧ ¬ Searched (1 / 2 ^ 99) 1 ∧
  Reads (2 ^ 134 / 2 ^ 181) (2 ^ 134 / 2 ^ 250) 37 13
/-- For each row and world that meet the premises which read no corrupt set, each guess has a set and a dealer that meet Premises. -/
def Fits : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U₀ i₀ w k, Premises (W := W) U₀ i₀ w k → ∀ fewest weak,
  ∃ (U : ∀ cs : Guess ρ, PieceSet (setting ρ (recast W cs))) (i : Guess ρ → Fin ρ.n),
    ∀ cs ∈ pairs W ρ.t fewest weak, Premises (W := recast W cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs w) k
def Claim : Prop := Numbers ∧ Factors ∧ Written ∧ (Values ∧ Readings) ∧ Fits ∧ NumbersNamedRnd
end Rime.AdaptiveNumbers
