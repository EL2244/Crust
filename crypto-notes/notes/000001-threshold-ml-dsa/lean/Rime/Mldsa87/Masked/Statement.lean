import Rime.Mldsa87.Masked.Statement.Recorded
import Rime.Mldsa87.Masked.Statement.Solvers
import Rime.Mldsa87.Model.FewerAttempts
import Rime.Mldsa87.Proof.GainsLooksSpec
import Rime.Mldsa87.Proof.KeyGeneration.Spec
/-! # The masked form at ML-DSA-87: the bound on forgery in the inner game

The game is the inner game of Rime.Mldsa87.Model.Protocol with the signer of Rime.Mldsa87.Masked.Model.Signing, on
typed oracles. Rime.Mldsa87.Masked.Statement.Bytes has these bounds on SHAKE256 and SHAKE128, with further terms.
Bound holds for each program that sends at most N messages and gains no more than v from its oracle calls
(Common.Gains). Counted puts in the gains of a classical adversary with q calls. Quantum puts in those of a quantum
adversary with q quantum calls in d layers and h classical calls. The right sides (termsMasked) hold advantages of
named reductions and terms in the gains, and no claim bounds the advantages. Rows gives the reductions as quantum
programs with counted calls, except those of the end at key-only forgery, which EndRows gives. Sides counts the
signatures, decapsulations and calls of F in Rows and shows the private oracles there uniform, and Names says which
attempts reach the ideal box.

*The wins.* The weak win asks that no honest party bound a session on the message. The released win asks that the
challenge input μ ‖ w₁ is not the pick of an attempt that each honest signer of a session on the message answered. The
strong win is the released win, or two different signatures with one input. A fourth win (Recorded.Released) reads the
hash c̃ in place of the input. Forgeries under HashML-DSA or with an external μ are no wins.

*The rows.* The claims hold at the 48 rows of Rime.Mldsa87.Model.Rows, each with its own K or with fewer attempts, but
more than T. The number of attempts is fixed with the row before the game, where the specification puts it in the
description that the adversary names. At the 20 rows with stock pieces the term MLWE is ML-DSA-87's own instance. At
the 28 rows with Gaussian pieces it is an instance of its own, at squared widths of 1.02 to 2.02 and 0.44 in the two
parts against the variance 2 of a stock key. No claim reduces it to that of ML-DSA-87, and the keys are not category 5
keys. At the seven Gaussian rows with T = N the bound holds the factor 1 / passRate, which Lean shows finite and does
not bound. The measured rate is 0.76 or more.

*The scale.* No claim gives any row a NIST level. With all advantages zero the classical bound is led by guesses of
32-byte values, about qG qRun (q + w N) / 2^256, where w counts the calls that one message stands for. At q = 2^128
and qG = qRun = 2^24 this is 2^-80 while w N is small beside q (computed), where proofs/rime.md has about 2^-101
at ML-DSA-65. The count w is under 2^32 up to five parties and under 2^41 above (computed). The numbers for quantum
adversaries are 2^-68 at all rows (Rime.Mldsa87.Masked.Statement.Number) and 2^-71 at stock rows (Stock), for one run
of the party h, under caps on calls and premises on the advantages. Rime.Mldsa87.Statement.Numbers has a bound term by term for classical adversaries in the forgery game.

*What the claims assume.*
* The corrupt set, an honest party h and a set C' of T - 1 parties that contains the corrupt ones are fixed first. The
cap qG counts the runs of h, and each run adds its terms.
* The inner game refuses steps past its caps, runs four checks on zero outputs that the specification lacks, and holds
one open session on a link. Rime.Mldsa87.Statement.Claims carries the weak and the released bound to the forgery game,
which has none of these traits, at twice the messages and offers and one term for zero outputs. The strong and the
fourth win and the numbers for quantum adversaries stand on the inner game alone.
* Fresh bytes are uniform, and no state is copied. Bound sessions are not covered. Wanted attempts (for the weak win)
and adaptive corruption have claims on the forgery game alone.
* The hashes are random oracles. ML-DSA-87 for identity keys, ML-KEM-1024 and F are fixed functions whose own hashes
stay apart from them. A signature that the identity scheme returns verifies (Fit).
* In the term euf the forger names rnd, and a message counts as signed only once a signature is returned. This asks
more than EUF-CMA of the hedged signer, which Rime.Mldsa87.Statement.IdentityClaims puts into the bounds of the
forgery game, and into these bounds for an adversary that chooses no rnd and asks for no run value in its other uses
of honest seeds (Inner), under a bound δ on the chance that the signer gives up.
* The chain ends in the smaller of SelfTargetMSIS and key-only forgery under a uniform key with all of t shown.
End.Hides leads from there to the standard's public key, for one more term of MLWE.
* The distinguisher of ML-KEM-1024 draws one seed for each of qRun runs in its first step, and Fit allows qRun up to
2^256. A program that draws each seed when a call first needs it has the same advantage (cca_late).
* The reductions draw from exact laws (discrete Gaussians, coins of bias 1 / M, the number of redraws) with no term
for their samplers. Only calls are counted, and not gates, time or memory.

No claim here says that an honest session gives a signature, and the runs of this game end at a response.
Rime.Mldsa87.Witness.HonestStatement shows that the masks cancel, Rime.Mldsa87.Standard.Statement that a signature
which Combine returns verifies, and Rime.Mldsa87.Witness.Statement runs a session in toy worlds where the matrix, the
key and the nonces are 0. No rate of success is
claimed. -/
open Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen
/-- A claim at each allowed row, world, set C' of T - 1 parties with its dealer ld, and allowed choice x, under Fit. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Masked.setting ρ W) → Fin ρ.n → Choice → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ W C' ld x, Fit C' ld → x.Ok → P ρ W C' ld x
/-- The bounds on the weak, released and strong wins (c) and on the win on c̃, at the gains v and N messages. The last
term pays for a recorded input whose c̃ of 64 bytes is zero. -/
def Under {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice)
    (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsMasked solvers C' x c ld A v N) ∧ (Recorded.game _ Released).chance A ≤
    termsMasked solvers C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 512))
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → Under C' ld x A v N
/-- The bounds for a classical adversary with q oracle calls. -/
def Counted : Prop := Each fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  Under C' ld x A (Gains.counted q) N
/-- A quantum adversary of the inner game, which gets the honest identity keys. -/
abbrev Foe {G : Setting} (T : Signer G) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Call T) Call.Reply (Forgery G)
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its messages are classical,
and its chance is that of its shadow, the classical program of Quantum.Statement.Model. -/
def Quantum : Prop := Each fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
  Under C' ld x A.shadow (looks q d h) N
/-- The game answers an oracle call by one call of a random oracle at the same point, with no draw and no change of state,
and the game of the fourth win has the same answers. -/
def Host : Prop := ∀ (G : Setting) (T : Signer G) c E z s,
  (game T c).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (Recorded.game T E).host = (game T c).host
/-- The rows of all reductions but those of the end at key-only forgery, in each run r. That they cover the terms is read,
and not proved. -/
def Rows : Prop := Each fun ρ W C' ld x => ∀ r, RowsKey (Masked.signer ρ W) (Share.work ρ) C' ld r ∧ RowsMasked C' ld x r
/-- A call that asks the ideal box for an attempt that does not meet ok. -/
def Odd {t : ℕ} (ok : Core.Try t → Prop) : Core.Call t ⊕ Empty → Bool
  | .inl (.draw a) => !decide (ok a)
  | _ => false
/-- The ideal box caps neither the number h of honest signers nor L and M of an attempt. The layer into it names only
attempts with h at most min(T, N - f), for f corrupt parties, and with the row's L and M. -/
def Names : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) x s,
  Law.Calls (Odd fun a => a.h ≤ min ρ.t (ρ.n - #W.C) ∧ a.D = ρ.L ∧ a.M = Core.rowM ρ) ((Core.Many.toIdeal C').host x s) 0
/-- The signatures, decapsulations and calls of F of the reductions are counted by the messages, and each private oracle
of a layer of Rows is uniform on a finite type. -/
def Sides : Prop := Each fun ρ W C' ld _ => ∀ r, AsksKey (Masked.signer ρ W) (Share.work ρ) C' ld r ∧
  FlatKey (Masked.signer ρ W) C' ld r ∧ Flat (Share.toSums C').ν ∧ Flat (Core.Many.toIdeal C').ν
/-- The claims together. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Host ∧ Rows ∧ Names ∧ Sides
end Rime.Mldsa87.MaskedForm.Bound
