import Refine.MoulinSealedBound.Keys.Fresh.Statement
import MoulinMajority.Sealed.OnBytes.Keys.Starts.Counts
/-! # The sealed game on the code with key generation, with no copy and no repeated draw, counted in starts

The bounds of `Keys/Fresh/Statement` charge a batch of 32 attempts to each step, and so end at 2^59 steps. Here the attacker asks for at most U starts over all machines, and for at most V at the least honest
signer (the one with the lowest index) of the batch that the start names, refused starts included. The caps ask for room for U + 1 batches and for the attempts of V + 1 batches, so they allow U = 2^64 - 1, V = 2^59 - 1 and just under 2^78 steps. No count, budget or
cap stands in the goal. A batch of 32 takes one start at each honest party and one at its least honest signer, so among 25 parties these counts hold 2^59 - 1 batches, or about 2^64 attempts and 2^63.2 signatures, in about 2^71 steps.
The solvers against the KEM test the goal of `Keys/Statement` with these counts of identifiers added.

Limits. Those of `Keys/Fresh/Statement` but for the cap on steps. The cap on keys counts a start at each honest member for each run and retry, so one key takes R ≥ 17 in `AtSize`, a factor of 2^4.2 on the key-only term, and 2^23 starts hold about 2^19 keys.
A start needs no approval here, so about 2^59 starts at one honest machine, refused and failed ones included, leave the premises for all keys, and each is charged 32 attempts. The code does not count starts, so the caps on them
are duties of the callers. No machine knows whether it is the least honest signer. At 17 of 25, a cap at each machine gives 2^59 - 1 batches if one signing set is fixed, and about 2^56 otherwise (by hand).
The terms grow with the steps: at 2^72 steps among 25 machines the term for guessed coins and ciphertexts is 2^-95, and the solvers decapsulate about 2^83 times. Work is not counted. The reduction as written takes over 2^176 steps at 2^59
steps and voids the key-only term from about 2^53 steps over 2^23 starts of key generation and 2^59 over the 17 starts of one key (2^47 and 2^53 at the quantum price, by hand), so above these counts, and at those of `AtSize` for each R, the claims
have content only for a reduction with indexed tables, which is not written. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum
from about 2^25 steps and the terms of those 17 starts from about 2^44 (2^7 and 2^26 at the quantum price, for calls in superposition), with private oracles free. With no
step the relay voids the sum from about 2^110 calls on whole streams, or 2^92 in superposition. `AtSize` shows no start, its KEM hides nothing, and no quantum figure is
given. -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Starts
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (Least)
open MoulinMajority.Sealed.OnBytes.Keys.Starts (few Suffices)
open Refine.MoulinSealedBound.Keys.Fresh (Sound forgedFree)
variable {G : Setup} {α : Type}

/-- The call asks for a start. -/
def opens : Call G → Bool | .step _ _ (.inr (.open ..)) => true | _ => false
/-- The call asks for a start at the least honest signer of the batch that its bytes name. -/
def leads (T : Site) : Call G → Bool
  | .step i _ (.inr (.open _ task ..)) => decide (∃ t y, (decodeParts task).bind (T.shape (G := G)) = some (t, y) ∧ Least i t) | _ => false
/-- The S starts of key generation stay within the cap on keys. At most U starts in all and V at a least honest signer, with no copy and no repeated draw. -/
def Sparing (T : Site) (A : Adversary G α) (S U V : ℕ) : Prop := S ≤ G.maxKeys ∧ ∀ i, Law.Calls opens (A i) U ∧ Law.Calls (leads T) (A i) V ∧ Sound (A i) []
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S U V A, Suits T G K → Suffices G U V (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing T A S U V → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (few U V forgedHere) m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- The same from EUF-CMA of the stock signer with the standard's public key and at most L passes of its loop, after 2^38 signatures and with any solver of linear inequalities, as in
`MoulinMajority/Statement`. -/
def FromStock : Prop := ∀ (G : Setup) (T : Site) K r n M S U V A, Suits T G K → Suffices G U V (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing T A S U V → ∀ L pre solver, 814 ≤ L → L ≤ 2 ^ 64 → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  let F κ := forgerLate G κ ((RealKem.unlayer K T.wire).run B)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre solver (2 ^ 38) (LowBits.silent .rom (F κ))) + 1 / 2 ^ 199 + fixedPoint c (moves m)) +
    collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (few U V forgedHere) m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- The same from ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def FromLattices : Prop := ∀ (G : Setup) (T : Site) K r n M S U V A, Suits T G K → Suffices G U V (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing T A S U V → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  let F κ := forgerLate G κ ((RealKem.unlayer K T.wire).run B)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (F κ)) + World.rom.stmsis65 (Ladder.toStmsis .rom true (F κ)) + fixedPoint c (moves m)) +
    collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (few U V forgedHere) m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S U V (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K →
  Suffices G U V (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing T A.shadow S U V →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  chance T K r forgedFree A.shadow ≤ (√(loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire (few U V forgedHere) m S B + 1 / 2 ^ 1900)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S U V pre A, Suits T G K → Suffices G U V (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing T A S U V → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r found A ≤ loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (few U V (RealKem.exposed T.wire)) m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S U V pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K →
  Suffices G U V (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing T A.shadow S U V →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  chance T K r found A.shadow ≤ (√((loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire (few U V (RealKem.exposed T.wire)) m S B + 1 / 2 ^ 1900)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- At 17 of 25 with 8 corrupt parties, up to R ≤ 2^23 starts of key generation, 2^64 - 1 starts in all, 2^59 - 1 at a least honest signer, 2^72 steps and 2^128 calls, the premises on the setup and the KEM can be met, and for each KEM
that fails with chance at most 2^-174 and has a spread of at most 2^-255 the bound is R (1.07 (Y + 2^-383)^(511/512) + 2^-132) + 2 Z + 2^-94, where Y bounds each key-only forger and Z both solvers against the KEM. -/
def AtSize : Prop := System.Platform.numBits = 64 → ∀ R ≤ 2 ^ 23, Suffices (sized R) (2 ^ 64 - 1) (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 72) (2 ^ 72 + 25) ∧
  (∃ T K, T.home = 0 ∧ Suits T (sized R) K ∧ K.fail ≤ 1 / 2 ^ 174 ∧ RealKem.spread K ≤ 1 / 2 ^ 255) ∧
  ∀ (T : Site) K r (A : Adversary (sized R) Claim) (Y Z : ℝ), Suits T (sized R) K → K.fail ≤ 1 / 2 ^ 174 → RealKem.spread K ≤ 1 / 2 ^ 255 → (∀ i, Law.Calls Call.isOra (A i) (2 ^ 128)) →
    Paced A (2 ^ 72) R → Sparing T A R (2 ^ 64 - 1) (2 ^ 59 - 1) → let B := (relay T K _ _).run ((lift T K _ _).run A)
    (∀ κ < R, World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) ≤ Y) →
    (∀ b, RealKem.advantage K T.wire b (few (2 ^ 64 - 1) (2 ^ 59 - 1) forgedHere) (2 ^ 8 * R) B ≤ Z) →
    chance T K r forgedFree A ≤ R * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 132) + 2 * Z + 1 / 2 ^ 94
end Refine.MoulinSealedBound.Keys.Starts
