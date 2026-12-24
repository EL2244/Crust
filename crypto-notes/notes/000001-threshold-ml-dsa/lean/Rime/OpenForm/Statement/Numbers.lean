import Rime.OpenForm.Statement.Bound
import Rime.Proof.Costs.AskSpec
import Rime.Proof.LateKeys.Wide
import Rime.Statement.Problems
/-! # The bound on forgery in the open form, with numbers

Let ε = ((T + 1) Q_h + 2^35 (Q_m + 1) + 2^86) / 2^256 for Q_h hash calls and Q_m moves. Within the caps below,

  Pr ≤ Σ_h [ (85 + Q_run / 2^15) ε + ID + Σ_r ( (1.001 Q_run + 11) ε + Σ CCA + Σ PRF + STREAMS + Σ SESSION + MSIS
                                              + (1.48 MLWE^p + c End + ε) / p_pass ) ].

The outer sum is over the honest parties h, each taken in turn as the party with at most Q_g runs, and r ranges over these
runs. The exponent p is above 0.9996. The factor c is 1.48 for the weak win, and 5.2 for the released and the strong win.
End is the smaller of ST^p and NMA^p + MLWE65^p + ε. The sum of CCA has N² Q_run terms for each run, that of PRF one for each
honest party's own key and one for the key of the hidden piece, and that of SESSION one for each honest party. SESSION is absent for the weak win, and MSIS stands for the strong win
alone. The rate p_pass at which a piece is kept is 1 whenever T < N. At the four lines with T = N the claim gives
no lower bound on it, so no claim shows a right side below 1 there.

Limits:
* The adversary is classical, corruption is static, and SHAKE256 and SHAKE128 are random oracles.
* Each signature that the identity scheme returns verifies. Identity and session keys enter by the game in which the
  forger names rnd, which asks more than EUF-CMA of the hedged signer.
* The adversary sees that a step refused, and not why.
* The weak win excuses each message on which some honest party revealed. The released win excuses each challenge input
  that Open.Given holds, whether or not a response was sent. The strong win also counts two different signatures on one input.
* MLWE is an instance of its own, at the Gaussian law of a piece, and STREAMS is an assumption on F beside that of a PRF.
* The bound grows with Q_g Q_run. With all advantages at 0, at 3 of 5 with no corrupt party, Q_h = 2^128 and Q_m = 2^93, it is
  2^-116.6 at Q_g = 1 and Q_run = 5. The terms of one party are 2^-77.6 at Q_g = Q_run = 2^24, and pass 1 near 2^63, within
  the caps. These powers are computed from the formula and are not clauses. -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Bound Rime.Keygen Rime.Encoding
open Rime.Open (setting signer)
variable {ℓ : Line} {W : World ℓ.n}

/-- The premises, on a set U of T - 1 parties, a party i, the encodings w and the counts k of the win. -/
structure Premises (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (w : Wire (setting ℓ W)) (k : Model.Counts) : Prop where
  honest : W.h ∉ W.C
  covers : W.C ⊆ U.1
  deals : dealer U = some i
  sound : ∀ seed ctx m rnd s, W.identity.sign (W.identity.gen seed).2 ctx m rnd = some s → W.identity.verify (W.identity.gen seed).1 ctx m s
  encodes : (Injective w.vk ∧ Injective w.ek ∧ Injective w.ct) ∧
    (∀ x, (w.vk x).length = 2592) ∧ (∀ x, (w.ek x).length = 1568) ∧ ∀ x, (w.ct x).length = 1568
  form : w.pre = "rime/open-65/"
  counts : Covers W k
/-- The caps: 2^64 sessions and 2^68 commitments under a key, 2^64 runs, and 2^94 offers of the world, which cover fewer than 2^93 of the win. -/
structure Capped (W : World ℓ.n) : Prop where
  (sessions : W.qS ≤ 2 ^ 64) (commits : W.qC ≤ 2 ^ 68) (offers : W.qOff ≤ 2 ^ 94) (runs : W.qRun ≤ 2 ^ 64)

/-! ## The two problems that Rime/Statement/Problems.lean does not name -/
/-- MSIS of ML-DSA-65 at the bounds of its strong unforgeability (Common.World.msis65), for a solver that reads the matrix. -/
def msisAdv (B : Mat → Prog Bytes (fun _ => Out) (Vec 5 Fq × Vec 6 Fq)) : ℝ := Common.World.rom.msis65 fun a => B a.2
/-- Tell the blocks of F that a nonce reads, under a fresh uniform key and label for each call, from uniform blocks. -/
def streamsAdv (F : Prf) (D : Prog Unit (fun _ => Strings) Bool) : ℝ := Rime.streams F D

/-! ## The reductions

Each is a chain of layers around the adversary, and a layer runs the program above it once. Those of key generation are
the layers of Rime/Statement/Reductions.lean, which describes them, but kemDistinguisher is the late one of Rime/Statement/LateKeys.lean, which draws each seed
when a call first needs it. r numbers the runs of the party h. -/
/-- An adversary of the inner game, on typed uses of SHAKE256 and on SHAKE128. -/
abbrev Inner (ℓ : Line) (W : World ℓ.n) := (Party (setting ℓ W) → Option (setting ℓ W).W.identity.VK) →
  Prog (Wide.Ask Wide.Plain) (Wide.Ask.Reply (Call.Reply (T := signer ℓ W))) (Forgery (setting ℓ W))
def direct {w : Wire (setting ℓ W)} (A : Adversary w) : Inner ℓ W :=
  (Wide.toWide (Whole.codeOpen w)).run ((toBoth (Whole.codeOpen w)).run ((down ℓ W _).run A))
variable (c : Win) (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (r : ℕ) (B : Inner ℓ W)
def keyStage := (Wide.toMat (signer ℓ W)).run B
def runStage := (upper U i (signer ℓ W) r).run (keyStage B)
/-- The program that plants ρ and A in run r and plays key generation without the hidden piece. -/
def dealtStage := (Wide.planted (signer ℓ W) U i r).run B
/-- The program that plays the sessions, and asks a box for the attempts of the signer that holds the hidden piece. -/
def triesStage := (Sess.toTries U).run (dealtStage U i r B)
/-- The same with an ideal box, which signs from the image of the hidden piece alone, in at most 480 tries. -/
def boxStage := (Core.Single.toIdeal ℓ W mark).run (triesStage U i r B)
abbrev frame (ℓ : Line) (W : World ℓ.n) := Core.Single.frame ℓ W (Constants.leastM ℓ) 480
def identityForger (j : HonestParty (setting ℓ W)) := (toSigner (setting ℓ W).W.identity j).run ((Shell.toEuf (signer ℓ W)).run (keyStage B))
def identityForgerHeads (j : HonestParty (setting ℓ W)) :=
  (toSigner (setting ℓ W).W.identity j).run ((Shell.toEuf (signer ℓ W)).run ((Whole.toRec (signer ℓ W)).run (keyStage B)))
def kemDistinguisher (j : ℕ) (l : Fin W.qRun) :=
  (Tool.Hyb.toPairLate (setting ℓ W).W.kem (ℓ.n ^ 2) j l).run ((toKem (signer ℓ W) c U i).run (runStage U i r B))
def prfDistinguisher (κ : HiddenKey (setting ℓ W)) := (toKey (setting ℓ W).W.prf κ).run ((toPrf (signer ℓ W) c U i).run (runStage U i r B)) ()
/-- The forger of party j's session key. Among the requests that passed the checks of a Sign it takes one valid signature of an honest party on a session that
this party never signed, and outputs it if the party is j. -/
def sessionForger (j : Sess.Signers W) := (toSigner W.identity j).run ((Sess.toForge U).run (dealtStage U i r B))
/-- The distinguisher for the streams. It takes the nonces of the box from its calls, at most 2 K Q_s of them. -/
def streamsDistinguisher := (Costs.toStreamsCut ℓ W (c = .weak)).run (triesStage U i r B) ()
/-- The solver of MSIS. It draws all pieces itself, and outputs the difference of two signatures on one challenge input. -/
def msisSolver := (Sess.toMsis (signer ℓ W) U).run (dealtStage U i r B)
def mlweDistinguisher := (Core.toKey (frame ℓ W) (.claim (c = .weak))).run (boxStage U i r B)
def selfTargetSolver := (Core.toSis (frame ℓ W)).run (boxStage U i r B)
def keyOnlyForger := Rime.rename ((Core.toMu (frame ℓ W)).run (boxStage U i r B))

/-! ## The terms -/
/-- The exponent p that two steps by Rényi divergence leave, at the orders 2^12 and 2^14. -/
def power : ℝ := (1 - 1 / 2 ^ 12) * (1 - 1 / 2 ^ 14)
def unit (ℓ : Line) (qH qM : ℕ) : ℝ := (((ℓ.t + 1) * qH + 2 ^ 35 * (qM + 1) + 2 ^ 86 : ℕ) : ℝ) / 2 ^ 256
def endFactor : ℝ := if c = .weak then 148 / 100 else 52 / 10
def endTerm (ε : ℝ) : ℝ := min (stmsisAdv (selfTargetSolver U i r B) ^ power)
  (nmaAdv (keyOnlyForger U i r B) ^ power + stockMlweAdv (keyOnlyForger U i r B) ^ power + ε)
def runTerms (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + 11) * ε
    + ∑ j ∈ range (ℓ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher c U i r B j l)
    + ∑ κ : HiddenKey (setting ℓ W), prfAdv W.prf (prfDistinguisher c U i r B κ)
    + streamsAdv W.prf (streamsDistinguisher c U i r B)
    + (if c = .weak then 0 else ∑ j : Sess.Signers W, namedRndAdv W.identity (sessionForger U i r B j))
    + (if c = .strong then msisAdv (msisSolver U i r B) else 0)
    + (148 / 100 * mlweAdv ℓ.dist.exact (mlweDistinguisher c U i r B) ^ power + endFactor c * endTerm U i r B ε + ε) /
      Core.passRate (setting ℓ W)
def identityTerms : ℝ := ∑ j : HonestParty (setting ℓ W),
  (namedRndAdv W.identity (identityForger B j) + namedRndAdv W.identity (identityForgerHeads B j))
/-- The terms for the party h of the world. -/
def partyTerms (ε : ℝ) : ℝ := (85 + W.qRun / 2 ^ 15) * ε + identityTerms B + ∑ r ∈ range W.qG, runTerms c U i r B ε
/-- Their sum over the honest parties. -/
def fewestTerms {w : Wire (setting ℓ W)} (A : Adversary w) (ε : ℝ) : ℝ :=
  ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) c U i (direct (moved h A)) ε

/-- The bound where some honest party made at most Q_g runs, and the bound where the party h did. -/
def Numbers : Prop := ∀ ℓ ∈ lines, ∀ (W : World ℓ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ c (A : Adversary w) qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    chance (shakes w) k True c A ≤ fewestTerms c U i A (unit ℓ qH qM) ∧
    chance (shakes w) k False c A ≤ partyTerms c U i (direct A) (unit ℓ qH qM)
/-- The range of p, the cases p_pass = 1, and the calls of the distinguisher for the streams. -/
def Figures : Prop := (9996 / 10000 ≤ power ∧ power ≤ 1) ∧ ∀ (ℓ : Line) (W : World ℓ.n), (ℓ.t < ℓ.n → Core.passRate (setting ℓ W) = 1) ∧
  ∀ c U i r (B : Inner ℓ W), Law.Calls (fun _ => true) (streamsDistinguisher c U i r B) (2 * ℓ.K * W.qS)
end Rime.Tie.OpenTie.Outer
