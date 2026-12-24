import Rime.Mldsa87.Statement.Claims
import Rime.Proof.LateKeys.Base
/-! # Rime at ML-DSA-87: the reductions

Each reduction is a chain of layers of the proof around the adversary, as in Rime.Statement.Reductions. A layer runs
the program above it once, with no rewinding, and answers its calls. U is the set of T - 1 parties that misses the
hidden piece, dl is the dealer of that piece, and r numbers the runs of key generation of the party h. The rows that
Solvers of Rime.Mldsa87.Statement.Numbers names count each reduction's calls of hashes. For an adversary that gets
whole streams, the layer that sorts byte strings reads the unread bytes of a stream from a table of its own. -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- An adversary of the proof's inner game, which has one random oracle for each use of SHAKE256, and SHAKE128 under
ExpandA. -/
abbrev Inner (ρ : Row) (W : World ρ.n) := Wide.Attacker (signer ρ W)
/-- The adversary as an adversary of the inner game, in the world that counts the runs of the party h. The layers pass
moves on as messages of the inner game and sort byte strings into uses of the hash. -/
def inner {w : Encoding.Wire (setting ρ W)} {whole : Bool} (h : Fin ρ.n) (A : Player (both (code w) whole) (Output ρ W)) :
    Inner ρ (counting W h) :=
  (Wide.toWide (code (wire h w)) whole).run ((toBoth (code (wire h w)) whole).run ((Model.down ρ (counting W h) _).run (moved h A)))
/-- The same with ExpandA as one random function of ρ. A call of SHAKE128 is answered by a random stream that yields the
matrix entry. -/
def keyStage (B : Inner ρ W) := (Wide.toMat (signer ρ W)).run B
/-- The program that plays key generation around run r of the party h, the run that the proof guesses to be the certified
one. It holds numbers in place of the secrets that later layers keep. -/
def runStage (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) := (upper U dl (signer ρ W) r).run (keyStage B)
/-- The program that signs by simulation in run r. The first layer plants the given ρ and A in the run and plays key
generation without the hidden piece. The second plays the sessions, with masks and pads removed. The third asks an
ideal box for each attempt, which signs from the image of the hidden piece alone. -/
def boxStage (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Core.Many.toIdeal U).run ((Share.toSums U).run ((Wide.planted (signer ρ W) U dl r).run B))
/-- The parameters of the ideal box: the rounding to cells, the cap Q_s K on attempts, the cap on the simulator's tries
for one attempt, and the law of a piece. -/
abbrev frame (ρ : Row) (W : World ρ.n) (tries : ℕ) := Core.Many.frame ρ W tries

/-- The forger of party i's identity key. It plays the game with the signing oracle in place of that key, and
searches replies of round 2, recovery data and reopened boxes for a signature that verifies under an honest party's key on a string never signed under that key.
From the first one on it refuses each message, and it outputs that signature if the key is party i's. -/
def identityForger (i : HonestParty (setting ρ W)) (B : Inner ρ W) := (toSigner (setting ρ W).W.identity i).run ((Shell.toEuf (signer ρ W)).run (keyStage B))
/-- The same forger, for an adversary whose output is replaced by the first recovery data that Recover accepts and whose ρ
begins like a prefix of the hash. It pays for inputs of FIPS 204's hash that could collide with Rime's own. -/
def identityForgerHeads (i : HonestParty (setting ρ W)) (B : Inner ρ W) :=
  (toSigner (setting ρ W).W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec (signer ρ W)).run (keyStage B)))
/-- The distinguisher for ML-KEM-1024. Shared keys of honest pairs before number j are uniform and later ones real. Number
j is the challenge if it lies under the key of run i, and otherwise the program returns false. Its first step draws
one seed for each run up to the cap, and kemDistinguisherLate, which has the same advantage, draws each seed when a
call first needs it. -/
def kemDistinguisher (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r j : ℕ) (i : Fin W.qRun) (B : Inner ρ W) :=
  (toPair (setting ρ W).W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run (runStage U dl r B))
/-- The same distinguisher, but it draws the seed of a run's key when a call first needs it, and not the seeds of all runs
up to the cap. -/
def kemDistinguisherLate (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r j : ℕ) (i : Fin W.qRun) (B : Inner ρ W) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run (runStage U dl r B))
/-- The distinguisher for F. Hidden keys before key i give random functions, key i is the challenge, and later keys are
real. -/
def prfDistinguisher (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (i : HiddenKey (setting ρ W)) (B : Inner ρ W) :=
  (toKey (setting ρ W).W.prf i).run ((toPrf (signer ρ W) (Model.claim weak) U dl).run (runStage U dl r B)) ()
/-- The distinguisher for MLWE. It uses the challenge as the image of the hidden piece, simulates signing, keeps FIPS
204's hash as an oracle of its own, and accepts if the adversary wins. -/
def mlweDistinguisher (tries : ℕ) (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Core.toKey (frame ρ W tries) (.claim weak)).run (boxStage U dl r B)
/-- The solver of SelfTargetMSIS. It uses the target for the key, passes each call that it has not programmed to the
problem's hash, and reads μ, w₁ and z off the forgery. -/
def selfTargetSolver (tries : ℕ) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Core.toSis (frame ρ W tries)).run (boxStage U dl r B)
/-- The key-only forger under a uniform key. It is the same simulation, which ends with μ and the signature. It reads the
hash at μ ‖ w₁ as the hash at μ' ‖ w₁, where μ' is the digest of the message μ, and outputs that message. -/
def keyOnlyForger (tries : ℕ) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  rename ((Core.toMu (frame ρ W tries)).run (boxStage U dl r B))
end Rime.Mldsa87.MaskedForm
