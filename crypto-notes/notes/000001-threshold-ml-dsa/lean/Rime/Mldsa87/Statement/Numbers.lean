import Rime.Mldsa87.Proof.End.Faces.WideSpec
import Rime.Mldsa87.Statement.IdentityClosed
import Rime.Mldsa87.Statement.LateKeys
/-! # Rime at ML-DSA-87: the bound with numbers, term by term

Let ε = (k Q_h + m (Q_m + 1) + 2^22 Q) / 2^256 for Q_h hash calls and Q_m moves. Here k is T + 1, or T + 2 for an
adversary that gets whole streams of SHAKE256, m is 2^35 up to five parties and 2^42 above, and Q is the largest of
the world's count of runs, its count of sessions under a key and 2^-30 times its count of offers, rounded down. Within
the caps (2^64 runs, fewer than 2^93 offers, and 2^68 commitments and 2^64 sessions under a key), where Q is at most
2^64,

  Pr ≤ Σ_h [ (75 + 2 N + Q_run / 2^15) ε + ID + Σ_r ( (1.001 Q_run + (3 N + 5) / 2) ε + Σ CCA + Σ PRF
                                                      + (b MLWE^p + c End + ε) / p_pass ) ].

The outer sum is over the honest parties h, each taken in turn as the party with at most Q_g runs, and r ranges over
these runs. It multiplies every term by the number of honest parties. Σ CCA has N² Q_run terms in each run, and Σ PRF
one for each hidden key of F. End is the smaller of ST^p and NMA^p + MLWE87^p + ε, for SelfTargetMSIS of ML-DSA-87,
key-only forgery of stock ML-DSA-87 and its own MLWE. ID is the sum of two terms of EUF-CMA for each honest identity
key, plus 2 N ((2 Q_m + 4) δ + (1 + Q_run / 2^22) ε), where δ bounds the chance that the identity signer gives up.
NamedRnd and FlagsNamedRnd need no δ, and stand in the game where the forger names rnd. In the code ρ.t and ρ.n are T
and N, q and N are Q_h and Q_m, and the world's counts of runs are Q_g and Q_run, which cover the counts of the win.
The weak win asks that no honest party bound a session on the message under this group. The released win asks only
that μ ‖ w₁ is not the pick of an attempt that each honest signer answered.

Rows with stock pieces exist for 2 ≤ T ≤ N ≤ 5. There p is above 0.9996, b is 1.5, c is 1.5 for the weak win and 5.2
for the released win, the term MLWE is ML-DSA-87's own instance, and p_pass is 1. At the rows with Gaussian pieces p
is above 0.9921, b is 3.6, and c is 3.6 and 20. There the term MLWE is an instance of its own: discrete Gaussians with
squared widths 1.02 to 2.02 on s₁ and 0.44 on s₂, against the variance 2 of the stock key. No claim reduces it to
ML-DSA-87's instance, and all rows with six to eight parties rest on it. These keys have the format of ML-DSA-87 and
less security, and are not category 5 keys. The rate p_pass is 1 for T < N. At the seven Gaussian rows with T = N it
is above 0 and has no other bound here.

*The premises.* The party h is honest, the corrupt set lies in the set U of T - 1 parties, dl is the least party
outside U, and a signature that the identity scheme returns verifies (Fit). The check on empty deals is on, or N = T +
1 (Tests.Ok). Public values have one encoding each, with the lengths of ML-DSA-87 and ML-KEM-1024, under the prefix
rime/masked-87/ or rime/flags-87/ (Wired). The counts of the world, which ε, the reductions and the caps read, cover
the counts of the win, with 2 j + 1 offers for j offers (Counts.Under). Q_h counts the adversary's own calls. Q_m
counts all its moves, refused ones too.

*The model.* The claims hold for static corruption and classical adversaries, with SHAKE256 and SHAKE128 as random
oracles, under the limits in the headers of Rime.Mldsa87.Model.Game and Rime.Mldsa87.Statement.Claims. ML-DSA-87 for
the identity keys, ML-KEM-1024 and F are fixed functions whose own hashes stay apart from the two oracles. This
premise asks more than at ML-DSA-65: the group key now calls the hash at the lengths of an identity key (2,592, 1,088
and 64 bytes), so lengths do not part the two uses. No claim at ML-DSA-87 lets the identity scheme call the oracles.
No running time is counted, only calls, and a term has content through its written reduction alone. Reductions keep
private random functions and draw from exact laws (discrete Gaussians, biased coins and laws given an event), with no
term for samplers. Solvers lists the rows that give each reduction as a quantum program. They allow a lattice
reduction up to 2^41 calls of its own for each move, and 2^50 above five parties (computed, at 480 tries). These
counts are loose, and m does not bound them. That the rows cover every term is read, and not proved. No claim here is
on the strong win, adaptive corruption or correctness.

*The scale.* The unit ε counts guesses of 32-byte values, so its scale 2^-256 is that of the bound at ML-DSA-65. At
one counted run, with no corrupt party and k = T + 1, the multiples of ε come to about 2^-247 Q_h at 2 of 2 and 2^-244
Q_h at 5 of 5 (computed). The moves weigh in ε too: it is at least 2^-221 Q_m, and 2^-214 Q_m above five parties. So
no right side is below 2^-215. If the world's counts are at most those that Q_m moves can make, the last term of ε is
at most 2^-13 of the second (Linear). The bound grows with Q_g Q_run. At Q_h = 2^128 it passes 1 near Q_g = Q_run =
2^62, within the caps, and at Q_g = Q_run = Q_m = 2^64 it is above 2^-29 (2^-22 above five parties) with no hash call.
Scale states the floor 2^-215, the value 1 at Q_g = Q_run = 2^64 from Q_h = 2^128 on, and the last two figures. The
point near 2^62 is computed. No claim gives any row a NIST level.

Idle reads the right sides of Hedged, in one toy world for each row and corrupt set, at an adversary that makes no
call and no move. Each advantage is then 0, and the multiples of ε remain. It shows nothing on an adversary that
plays, and nothing at the Gaussian rows with T = N. Premised meets the premises at all 48 rows, with no run of the
game. -/
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Numbers
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
open Rime.Identity (hedged)
open Rime.Mldsa87.MaskedForm.Model.Identity (Rarely hedgedForger hedgedForgerHeads)
variable {ρ : Row} {W : World ρ.n}
/-- Key-only forgery of stock ML-DSA-87 under the standard's public key, which shows t₁ alone, with the hash as a random
oracle. A is uniform and apart from ρ, the key is an ideal draw, and SampleInBall reads at most 256 bytes (it runs out
with a chance near 2^-331 (computed), which no term pays). The forger D reads all of t, so it is run on t₁ with a low
part drawn at random. -/
def nma (D : KeyOnly) : ℝ := forge (fun A => stockKey.map fun s => shownHigh (image A s)) (fillLow D)
/-- ML-DSA-87's own MLWE, for the distinguisher that runs the same forger and the verifier on the challenge. -/
def stockMlwe (D : KeyOnly) : ℝ := mlweAt stockKey (judge shownHigh (fillLow D))
section
variable (weak : Bool) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n)
/-- End, for run r. The simulator makes at most 480 tries for one attempt. -/
def endTerm (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  min (selfTarget (selfTargetSolver 480 U dl r B) ^ expo ρ)
    (nma (keyOnlyForger 480 U dl r B) ^ expo ρ + stockMlwe (keyOnlyForger 480 U dl r B) ^ expo ρ + ε)
/-- The terms of run r: N² Q_run terms of ML-KEM-1024, one term of F for the root key of each honest party, the key of
each honest pair and the key of the hidden piece, and the lattice terms. -/
def runTerms (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + (3 * ρ.n + 5) / 2) * ε
    + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, cca W.kem (kemDistinguisherLate weak U dl r j l B)
    + ∑ κ, prf W.prf (prfDistinguisher weak U dl r κ B)
    + (mlweFactor ρ * mlweAt ρ.dist.exact (mlweDistinguisher 480 weak U dl r B) ^ expo ρ
        + endFactor ρ weak * endTerm U dl r B ε + ε) / Core.passRate (setting ρ W)
/-- The terms for the party h of the world, with id for the identity keys. -/
def partyTerms (B : Inner ρ W) (ε id : ℝ) : ℝ :=
  (75 + 2 * ρ.n + W.qRun / 2 ^ 15) * ε + id + ∑ r ∈ range W.qG, runTerms weak U dl r B ε
end
/-- The terms for the identity keys in the game with named rnd, which need no δ. -/
def namedRndTerms (B : Inner ρ W) : ℝ := ∑ l, (euf W.identity (identityForger l B) + euf W.identity (identityForgerHeads l B))
/-- ID. A forger with no forgery returns the signature d on a string that is no formatted message. -/
def identityTerms (δ : ℝ) (d : W.identity.Sig) (B : Inner ρ W) (ε : ℝ) (N : ℕ) : ℝ :=
  ∑ l, (hedged W.identity (hedgedForger l d B) + hedged W.identity (hedgedForgerHeads l d B)) +
    2 * ρ.n * ((2 * N + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
/-- **The masked form.** The first bound is the sum over the honest parties. The second counts the runs of the fixed
honest party h and has no such sum. -/
def Hedged : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Closed.Capped W →
  ∀ δ d (x : Tests) (k : Model.Counts) weak q N w whole (A : Player (both (code w) whole) (Output ρ W)), Rarely W.identity δ → x.Ok ρ →
    k.Under W → Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h A) ε
      (identityTerms (W := counting W h) δ d (inner h A) ε N) ∧
    chance x _ k False weak A ≤ partyTerms weak U dl (direct A) ε (identityTerms δ d (direct A) ε N)
/-- **Accept bits first**, where Q_m counts each Respond as a move. A forgery on an attempt that each honest signer
flagged is no released win, also if no response was sent, so this notion is weaker than that of the masked form. -/
def FlagsHedged : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Closed.Capped W →
  ∀ δ d (x : Tests) (k : Model.Counts) weak q N w whole (A : Flags.Player (both (code w) whole) (Output ρ W)), Rarely W.identity δ → x.Ok ρ →
    k.Under W → Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h (Flags.lifted A)) ε
      (identityTerms (W := counting W h) δ d (inner h (Flags.lifted A)) ε N) ∧
    Flags.chance x _ k False weak A ≤
      partyTerms weak U dl (direct (Flags.lifted A)) ε (identityTerms δ d (direct (Flags.lifted A)) ε N)
/-- The masked form, with the identity keys in the game with named rnd. -/
def NamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Closed.Capped W →
  ∀ (x : Tests) (k : Model.Counts) weak q N w whole (A : Player (both (code w) whole) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    chance x _ k True weak A ≤
      ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h A) ε (namedRndTerms (W := counting W h) (inner h A)) ∧
    chance x _ k False weak A ≤ partyTerms weak U dl (direct A) ε (namedRndTerms (direct A))
/-- Accept bits first, with the identity keys in the game with named rnd. -/
def FlagsNamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Closed.Capped W →
  ∀ (x : Tests) (k : Model.Counts) weak q N w whole (A : Flags.Player (both (code w) whole) (Output ρ W)), x.Ok ρ → k.Under W →
    Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h (Flags.lifted A)) ε
      (namedRndTerms (W := counting W h) (inner h (Flags.lifted A))) ∧
    Flags.chance x _ k False weak A ≤ partyTerms weak U dl (direct (Flags.lifted A)) ε (namedRndTerms (direct (Flags.lifted A)))
/-- At the rows with stock pieces the term MLWE reads the key law of ML-DSA-87, by definition, and a piece drawn from
uniform bytes has this law, given that its draw succeeds. -/
def Stock : Prop := PieceDist.exact .uniform = stockKey ∧ PieceDist.given .uniform = stockKey
/-- The rate at which a piece is kept is above 0 at each row. -/
def Kept : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, 0 < Core.passRate (setting ρ W)
/-- The game answers an oracle call by one call of a random oracle, the layers down to the inner game make a quantum
adversary with the same counts, and each reduction is a quantum program around it with counted calls. -/
def Solvers : Prop := (Model.Host ∧ Lifts ∧ Flags.Host ∧ Flags.Lifts) ∧ Joined.Rows ∧ Joined.EndRows ∧ Identity.Rows ∧ LateRows
def Claims : Prop := (Hedged ∧ FlagsHedged) ∧ (NamedRnd ∧ FlagsNamedRnd) ∧ (Figures ∧ Stock ∧ Kept) ∧ Solvers

/-- At each row with at most m parties and with stock pieces or T < N, and for each corrupt set of fewer than T parties, a
world with toy primitives meets the premises, the caps and δ = 0 at g runs of one party and r runs in all, with the
last term of ε at its largest, 2^86. Some adversary makes no call and no move. For this adversary, at Q_h = 2^128 and
Q_m = 2^93, for each d and both wins, the right side with the sum over the honest parties is at most 2^-a, and that
for the fixed party at most 2^-b. The minimum in End hides one of its branches, so the last clause reads both. -/
def IdleAt (whole : Bool) (m g r a b : ℕ) : Prop := ∀ ρ ∈ allowed, ρ.n ≤ m → ρ.dist = .uniform ∨ ρ.t < ρ.n →
  ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (w : Wire (setting ρ W)) (k : Model.Counts), (W.C = C ∧ W.h = h) ∧
    (W.qG = g ∧ k.qG = g ∧ W.qRun = r ∧ k.qRun = r ∧ overhead W = 2 ^ 86) ∧ Bound.Fit U dl ∧ k.Under W ∧ Wired w ∧ Closed.Capped W ∧ Rarely W.identity 0 ∧
    ∃ A : Player (both (code w) whole) (Output ρ W), (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ Sends Sum.isLeft A q) ∧
      (∀ d weak, let ε := eps (Closed.size ρ W whole (2 ^ 128) (2 ^ 93))
        ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h A) ε
          (identityTerms (W := counting W h) 0 d (inner h A) ε (2 ^ 93)) ≤ 1 / 2 ^ a ∧
        partyTerms weak U dl (direct A) ε (identityTerms 0 d (direct A) ε (2 ^ 93)) ≤ 1 / 2 ^ b) ∧
      ∀ j, selfTarget (selfTargetSolver 480 U dl j (direct A)) = 0 ∧ nma (keyOnlyForger 480 U dl j (direct A)) = 0 ∧
        stockMlwe (keyOnlyForger 480 U dl j (direct A)) = 0
/-- Up to five parties, for an adversary that gets the bytes that the specification reads: 2^-116 and 2^-118 at one
counted run and five runs in all, and 2^-74 and 2^-77 at 2^24 runs on both counts. With whole streams these are
2^-115, 2^-118, 2^-74 and 2^-76. Up to eight parties, with whole streams: 2^-110 and 2^-113 at one counted run and
eight runs in all. -/
def Idle : Prop := (IdleAt false 5 1 5 116 118 ∧ IdleAt false 5 (2 ^ 24) (2 ^ 24) 74 77) ∧
  (IdleAt true 5 1 5 115 118 ∧ IdleAt true 5 (2 ^ 24) (2 ^ 24) 74 76) ∧ IdleAt true 8 1 8 110 113
/-- At each row, and for each corrupt set of fewer than T parties, a world with toy primitives meets the premises of all
four bounds, at the specification's checks and with counts that allow one key generation and one session. -/
def Premised : Prop := ∀ ρ ∈ allowed, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (w w' : Wire (setting ρ W)) (k : Model.Counts) (x : Tests), (W.C = C ∧ W.h = h) ∧
    Bound.Fit U dl ∧ k.Under W ∧ Wired w ∧ Flags.Wired w' ∧ Closed.Capped W ∧ Rarely W.identity 0 ∧ x = ⟨false, true⟩ ∧ x.Ok ρ ∧
    ρ.n ≤ k.qRun ∧ 1 ≤ k.qG ∧ 2 * ρ.t ≤ k.qOff ∧ ρ.t ≤ k.qC ∧ 1 ≤ k.qS
/-- Limits of the bound, for each adversary. The terms of one party are above 2^-215 at all counts. At 2^64 runs on both
counts they are at least 1 from 2^128 calls on, and at least 2^-29 (2^-22 above five parties) at 2^64 moves and no
call. -/
def Scale : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) weak (U : PieceSet (setting ρ W)) dl (B : Inner ρ W) whole (id : ℝ), 0 ≤ id →
  (∀ q N, 1 / 2 ^ 215 < partyTerms weak U dl B (eps (Closed.size ρ W whole q N)) id) ∧ (W.qG = 2 ^ 64 → W.qRun = 2 ^ 64 →
    (∀ q N, 2 ^ 128 ≤ q → 1 ≤ partyTerms weak U dl B (eps (Closed.size ρ W whole q N)) id) ∧
    (if ρ.n ≤ 5 then 1 / 2 ^ 29 else 1 / 2 ^ 22) ≤ partyTerms weak U dl B (eps (Closed.size ρ W whole 0 (2 ^ 64))) id)
/-- If the world counts at most Q_m runs, Q_m sessions and 2 Q_m + 1 offers, the count behind ε is linear in Q_h and Q_m. -/
def Linear : Prop := ∀ (ρ : Row) (W : World ρ.n) whole q N, W.qRun ≤ N → W.qS ≤ N → W.qOff ≤ 2 * N + 1 →
  Closed.size ρ W whole q N ≤ Wide.weight whole (ρ.t + 1) * q + (moves ρ + 2 ^ 22) * (N + 1)
def Witnesses : Prop := Idle ∧ Premised ∧ Scale ∧ Linear
end Rime.Mldsa87.MaskedForm.Numbers
