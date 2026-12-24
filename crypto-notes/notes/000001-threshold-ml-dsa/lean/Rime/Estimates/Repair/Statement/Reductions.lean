import Rime.Estimates.Repair.Proof.ExpandA.Game
import Rime.Proof.LateKeys.Base
/-! # Keys from seeds and repair: the reductions

Each reduction is a chain of layers of the proof around the adversary. A layer runs the program above it once, with no
rewinding, and answers its calls. U is the set of T - 1 parties that misses the hidden piece, dl is the dealer of that
piece, r numbers the runs of key generation of the party h, and c is the win. The reductions draw from exact laws,
among them the map from MLWE on the grid to a key with estimates, and no sampler of these laws is modelled. Two steps
are taken by choice on public data: the least cover of hidden seeds (cover) and the sorting of byte strings into uses
of the hash (Coding.sort), which is a program only where the encodings have decoders. The code of the layers lies
under Proof. The rows of solvers count the hash calls of each reduction but repairLister, whose term is statistical. -/
open Rime.Encoding Rime.Estimates.Repair.Whole
noncomputable section
namespace Rime.Estimates.Repair.Reductions
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen
variable [M : Caps] {ρ : Row} {W : World ρ.n}

/-- The setting of a row in a world: the number of parties, the threshold, the law of a piece, the weights of the even
split, and the world. -/
abbrev setting (ρ : Row) (W : World ρ.n) : Setting := Masked.setting ρ W
/-- The signer of a row, with accept bits first and estimates of the share. -/
abbrev signer (ρ : Row) (W : World ρ.n) : Signer (setting ρ W) := Masked.signer ρ W
/-- An adversary gets the honest parties' identity keys, calls SHAKE256 on byte strings and SHAKE128 at the inputs of
ExpandA, and makes moves. A call of SHAKE256 shows it the bytes of the model's answer at that input, then
zeros. -/
abbrev Outer (w : Wire (setting ρ W)) := Wide.Both (codeFlags w)
/-- An adversary with one random oracle for each use of SHAKE256, and SHAKE128 under ExpandA. -/
abbrev Inner (ρ : Row) (W : World ρ.n) := Wide.Attacker (signer ρ W)
/-- The adversary with each call of SHAKE256 sorted into its use. The sorting reads public bytes alone. -/
def direct {w : Wire (setting ρ W)} (A : Outer w) : Inner ρ W := (Wide.toWide (codeFlags w)).run A
/-- The same with ExpandA as one random function of ρ. A call of SHAKE128 is answered by a random stream that yields the
matrix entry. -/
def keyStage (B : Inner ρ W) : Attacker (signer ρ W) := (Wide.toMat (signer ρ W)).run B
/-- The program that serves repair from private tables and plays key generation around run r of the party h, the run that
the proof guesses to be the certified one. -/
def runStage (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) := (upper U dl (signer ρ W) r).run (keyStage B)
/-- The adversary of signing under the key of run r. The layer plants the given ρ and A in the run, and plays key
generation and repair without the hidden piece. -/
def signStage (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) := (Wide.planted Wide.tested (signer ρ W) U dl r).run B
/-- The program that signs by simulation in run r. It computes the estimates from noisy copies of the hidden piece, plays
the sessions with masks and pads removed, and asks an ideal box for each attempt. -/
def boxStage (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Rest.Core.Many.toIdeal U).run ((Rest.Share.toSums U).run ((Shown.toShown U).run (signStage U dl r B)))
/-- The parameters of the ideal box: the cap Q_s K on attempts, the cap on the simulator's tries for one attempt, the law
of a piece, and the variances of the noisy copies. -/
abbrev frame (ρ : Row) (W : World ρ.n) (tries : ℕ) := Rest.Core.Many.frame ρ W tries

/-- The forger of party i's identity key. It plays the game with the signing oracle in place of that key, names the
randomness of each signature, and searches replies of round 2, recovery data and reopened boxes for a signature that verifies under an honest party's key on a
string never signed under that key. From the first one on, the layer below repair refuses each message, and the forger outputs that signature if the key is
party i's. -/
def identityForger (i : HonestParty (setting ρ W)) (B : Inner ρ W) := (toSigner (setting ρ W).W.identity i).run ((Shell.toEuf (signer ρ W)).run (keyStage B))
/-- A forger of the same kind, for an adversary whose output is replaced by the first accepted recovery data whose ρ
begins like a prefix of the hash. It pays for inputs of FIPS 204's hash that could collide with Rime's own. -/
def identityForgerHeads (i : HonestParty (setting ρ W)) (B : Inner ρ W) := (toSigner (setting ρ W).W.identity i).run
  ((Whole.toEufOpen (signer ρ W)).run ((Moves.moves 0 (signer ρ W)).run ((Whole.toRec (signer ρ W)).run (keyStage B))))
/-- The distinguisher for ML-KEM-1024 in repair. The challenge is the helper's ciphertext number j under the key number i
that a new device published. -/
def repairDistinguisher (c : Win) (i j : ℕ) (B : Inner ρ W) :=
  (toLast (setting ρ W).W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting (signer ρ W) c).run (keyStage B))
/-- The program that gets the seed of key number i of repair and lists the ciphertexts that were met under it before
number j. The term slip is the chance that a new honest ciphertext is in the list or does not decapsulate. -/
def repairLister (c : Win) (i j : ℕ) (B : Inner ρ W) :=
  (toSlip (setting ρ W).W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting (signer ρ W) c).run (keyStage B))
/-- The distinguisher for ML-KEM-1024 in key generation. The challenge is the encapsulation number j between honest parties in the key generation of run r, if it lies
under the key of run i. It draws the seed of each other key when a call first needs it. -/
def kemDistinguisher (c : Win) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r j : ℕ) (i : Fin W.qRun) (B : Inner ρ W) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) c U dl).run (runStage U dl r B))
/-- The distinguisher for F. Hidden keys before key i give random functions, key i is the challenge, and later keys are
real. -/
def prfDistinguisher (c : Win) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (i : HiddenKey (setting ρ W)) (B : Inner ρ W) :=
  (toKey (setting ρ W).W.prf i).run ((toPrf (signer ρ W) c U dl).run (runStage U dl r B)) ()
/-- The distinguisher for MLWE, on the grid at rows with estimates and at ML-DSA-65's own key law at stock rows. It maps
the challenge to the image of the hidden piece and its noisy copies, simulates signing, and, with the released win read for the strong one, accepts if the adversary
wins. -/
def mlweDistinguisher (tries : ℕ) (c : Win) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Rest.Core.toGrid (frame ρ W tries) (.claim (c = .weak))).run (boxStage U dl r B)
/-- The solver of SelfTargetMSIS. It uses the target for the key, passes each call that it has not programmed to the
problem's hash, and reads μ, w₁ and z off the forgery. -/
def selfTargetSolver (tries : ℕ) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  (Rest.Core.toSis (frame ρ W tries)).run (boxStage U dl r B)
/-- The key-only forger under a uniform key. It is the same simulation, which reads the hash at μ ‖ w₁ as the hash at μ' ‖
w₁, where μ' is the digest of the message μ, and outputs that message with the signature. -/
def keyOnlyForger (tries : ℕ) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) :=
  rename ((Rest.Core.toMu (frame ρ W tries)).run (boxStage U dl r B))
/-- The solver of MSIS, for the strong win. It plays signing itself under the given matrix, and outputs the difference of
the two signatures' vectors z. -/
def msisSolver (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (r : ℕ) (B : Inner ρ W) := (Sess.toMsis (signer ρ W) U).run (signStage U dl r B)
end Rime.Estimates.Repair.Reductions
