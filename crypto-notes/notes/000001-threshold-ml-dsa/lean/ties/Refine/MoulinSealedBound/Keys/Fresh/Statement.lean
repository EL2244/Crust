import Refine.MoulinSealedBound.Keys.Statement
import Refine.MoulinSealedBound.WitnessAtSize
import MoulinMajority.Statement
/-! # The sealed game on the code with key generation, with no copy and no repeated draw

The bounds of `Keys/Statement` count a win only within the budget on forks and the cap on key generations, which the attacker can break at will. Here neither stands in the goal. The attacker
still names the period and the seed of each draw, but it copies no process, names no period and seed twice for one kind of task at one machine, and asks for at most as many starts of key generation as the cap on
keys. Then each forgery and each right secret counts, at the price of the bound within the budget and the caps plus one term for collisions among hashes, draws and nonces.
The benchmarks time these calls and resharing, under a caller that has no approvals and shows the result of confirm and empty last messages, which this game hides.

Limits. Those of `Keys/Statement` but for the budget and the cap in the goal, among them: the duties of the caller, one committee with one description for all key generations, KEM keys that are
honestly made also at corrupt members, no key file, no resharing, at most 2^59 steps, and no count of work. The code does not count starts, so the cap on them is a duty of the caller, which starts a key
generation only on an approval for one run. A run takes one start at each honest member, 17 in `AtSize` and 25 if all are honest, and the loss sums over these starts. A caller with uniform seeds
repeats one with chance at most M^2 / 2^513, and the step to it is by hand. The figure of `AtSize` is no margin: the advantages lead, and with the reduction as written, which takes over 2^176 steps at
2^59 steps (`Keys/Statement`), the first term is void from R = 14 to 25 by the order of evaluation, about the starts of one key, if no call is made. At 2^128 calls the
scans of its lists take over 2^191 steps, which void this term for each R that holds a key. It shows no start at this size, and its KEM hides nothing. -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Fresh
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
variable {G : Setup} {α : Type}

/-- The machine, the kind of the task, the period and the seed that a call names. -/
def named : Call G → List (Party G × Bytes × ℕ × Dig) | .step i _ (.inr (.open _ task period seed)) => [(i, Refine.Moulin.part task 1, period, seed)] | _ => []
/-- On each path no call copies a process, and none names a draw of L or of an earlier call. -/
def Sound : Prog (Call G) Call.Reply α → List (Party G × Bytes × ℕ × Dig) → Prop
  | .ret _, _ => True
  | .draw p k, L => ∀ b ∈ p.support, Sound (k b) L
  | .ask x k, L => (∀ i run p p', x ≠ .step i run (.inr (.copy p p'))) ∧ (∀ z ∈ named x, z ∉ L) ∧ ∀ y, Sound (k y) (named x ++ L)
/-- A valid signature under a stored key, on a message that no signing set has approved for it. -/
def forgedFree {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1)
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  S ≤ G.maxKeys → (∀ i, Sound (A i) []) → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire forgedHere m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- The same from EUF-CMA of the stock signer with the standard's public key and at most L passes of its loop, after 2^38 signatures and with any solver of linear inequalities, as in
`MoulinMajority/Statement`. -/
def FromStock : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  S ≤ G.maxKeys → (∀ i, Sound (A i) []) → ∀ L pre solver, 814 ≤ L → L ≤ 2 ^ 64 → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  let F κ := forgerLate G κ ((RealKem.unlayer K T.wire).run B)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre solver (2 ^ 38) (LowBits.silent .rom (F κ))) + 1 / 2 ^ 199 + fixedPoint c (moves m)) +
    collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire forgedHere m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- The same from ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def FromLattices : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  S ≤ G.maxKeys → (∀ i, Sound (A i) []) → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  let F κ := forgerLate G κ ((RealKem.unlayer K T.wire).run B)
  chance T K r forgedFree A ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (F κ)) + World.rom.stmsis65 (Ladder.toStmsis .rom true (F κ)) + fixedPoint c (moves m)) +
    collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire forgedHere m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → S ≤ G.maxKeys → (∀ i, Sound (A.shadow i) []) →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  chance T K r forgedFree A.shadow ≤ (√(loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  S ≤ G.maxKeys → (∀ i, Sound (A i) []) → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r found A ≤ loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (RealKem.exposed T.wire) m S B +
    (Gains.counted (n + 4 * M)).collide 1 (own G m) (1 / 2 ^ 512) + 2 / 2 ^ 1900
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → S ≤ G.maxKeys → (∀ i, Sound (A.shadow i) []) →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  chance T K r found A.shadow ≤ (√((loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire (RealKem.exposed T.wire) m S B + 1 / 2 ^ 1900)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- At 17 of 25 with 8 corrupt parties, up to R ≤ 2^23 starts of key generation, 2^59 - 25 steps and 2^128 calls, the premises on the setup and the KEM can be met, and for each KEM that fails with chance at most 2^-174 and has a
spread of at most 2^-255 the bound is R (1.07 (Y + 2^-383)^(511/512) + 2^-132) + 2 Z + 2^-120, where Y bounds each key-only forger and Z both solvers against the KEM. -/
def AtSize : Prop := System.Platform.numBits = 64 → ∀ R ≤ 2 ^ 23, Fits (sized R) (2 ^ 128 + 4 * (2 ^ 59 - 25)) (2 ^ 59 - 25 + 25) ∧
  (∃ T K, T.home = 0 ∧ Suits T (sized R) K ∧ K.fail ≤ 1 / 2 ^ 174 ∧ RealKem.spread K ≤ 1 / 2 ^ 255) ∧
  ∀ (T : Site) K r (A : Adversary (sized R) Claim) (Y Z : ℝ), Suits T (sized R) K → K.fail ≤ 1 / 2 ^ 174 → RealKem.spread K ≤ 1 / 2 ^ 255 → (∀ i, Law.Calls Call.isOra (A i) (2 ^ 128)) →
    Paced A (2 ^ 59 - 25) R → (∀ i, Sound (A i) []) → let B := (relay T K _ _).run ((lift T K _ _).run A)
    (∀ κ < R, World.rom.nma65 true (forgerLate _ κ ((RealKem.unlayer K T.wire).run B)) ≤ Y) → (∀ b, RealKem.advantage K T.wire b forgedHere (2 ^ 8 * R) B ≤ Z) →
    chance T K r forgedFree A ≤ R * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 132) + 2 * Z + 1 / 2 ^ 120
end Refine.MoulinSealedBound.Keys.Fresh
