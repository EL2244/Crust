import Refine.MoulinSealedBound.Moves.Statement
import MoulinMajority.Sealed.OnBytes.Moves.Filed.CallerStatement
/-! # The caller that reads key files, in front of the code

The caller of `OnBytes/Moves/Filed/CallerStatement` stands between the attacker and the game of `Moves/Statement`. Its text is the same, and its calls of the oracles, its reads of the directory and its steps go to the game on the code. It starts a new party only
on a key file that is valid under the public key of a stored share, and approves a string under 255 only for a report on a stored share. The goals hold the budget and the caps alone. A win on the code then costs three bounds on bytes and a
collision: the bound under the rule of `OnBytes/Moves/Vetted/Statement`, a forgery by the attacker that halts at the first start on another part, and a bound of `OnBytes/Moves/Statement`. The third pays for one ciphertext with two secrets and for two values under one
name outside the budget and the caps. `Transfer` alone bounds nothing: no claim bounds these goals with no caller, and a start on identifiers that the network names then wins a forgery (by hand).

*What stays ideal.* The caller is not translated code, and all limits in its file stand. It learns each store of each honest machine. From these it knows the keys, tests reports, and takes the two identifiers of the old sharing, which no file holds.
The crate's call that reads a key file tests the signature under the report's own key, so it takes a file that anyone has made (by a trial on the crate). So the caller narrows the trust of new parties and does not replace it.
The caller tests a decoded signature with the verifier of the model and reads the report by its own rule, so the crate's call is in no claim of this folder. That call takes the committee from the file. A valid file on a description outside the set-up is dropped here and not noted. It is one more forgery, and no term pays for it. The crate's own host of key runs and stores is not this caller, is in no claim, and tags the bytes of a share, a call that the duties of the caller exclude (by reading). The caller does not read the byte after confirm. That each start and approval of a real caller is one of
this caller is a step by hand, and no claim makes a history of the specification with a move a run of this game. All other limits and duties of `Moves/Statement` stand, but for the trust of new parties and the approval of a file on any report. So moves need no approval, and each key is as safe as the least committee.

*The attacker can still void the claims for all keys.* Each bid but the start of a new party passes with no test. So 4 steps at each honest party of one key generation end the budget, 8 at a committee of three with one corrupt member and 260 at the sizes of `Met`, and about 2^24 steps pass the cap on key
generations (by hand). The cap on resharings also stands in the goals and need not bind.

*Sizes*, by hand, at 2^128 calls. Each classical term of `Moves/Statement` triples. The key-only terms over 2^23 keys lead. By the linear rule for lattice
attacks in security/margins.md, a heuristic, in the model Gates, they give 2^-33, or 2^-10 at the blocks that the relay adds, and are void from about 2^161 and
2^138 calls (2^-28, 2^-5, 2^156 and 2^133 in the model Core). These figures take indexed tables and one pass over each stream, a form that is not written, and
`MoulinSealedBound/Moves/Statement` prices the relay and the reduction as written. At the blocks that the relay adds the bounds are void at the 2^160 calls of `Met`.
As written the relay alone, at over 2^47 steps for a call on a stream of a pair and one gate a step,
voids these terms from about 2^132 such calls (2^108.5 at the core-SVP estimate), and the reduction, by its nested processes alone, from about 2^52 steps at the core-SVP
estimate of 181.0 bits. The counts of steps take no call. At 2^128 calls the scans of its lists alone void these terms from about 2^23 steps, or 2^46 for one key (2^6 and
2^29 at the quantum price, for calls in superposition), with private oracles free. With a start at each step the search for coins gives 2^-66.4, or 2^-43 at the work of
the
solvers. These figures take one challenge to a key for each start and
private oracles as free. In the game of the
solvers, which allows 2^8 times more challenges, they are 2^-58.4 and 2^-35, and at one key of ML-KEM the second is 2^-27 among 256 machines and 2^-20 among 2^15. At the work of the solvers this search alone voids the bounds from about 2^171 calls, 2^163 in their game, and 2^155 to 2^148 at one key. The counts of `Met` pass these last two. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^96 classical calls at new points at the core-SVP estimate, and from 2^84 at the quantum one (code/calc/moulin/majority-sealed-terms.py). A generic classical search alone gives about 2^-70 for the key-only terms over 2^23 keys, at three calls of H for each call, or 2^-49 at the blocks that the relay adds. These keys cost 2^-108.4. The spread is a heuristic premise,
near 2^-255. There, failures and repeats of the KEM cost 2^-97 among 256 machines and 2^-80.8 among 2^15. With the failure rate 2^-174.8 in its place, repeats cost 2^-20 and 2^-0.6. The collision costs about 2^-257. The work of the caller on its lists is not counted.

*Calls in superposition.* `Derives` holds for all gains, and `Applies` gives the premises of the bounds on bytes in their forms by gains. `Quantum/Statement` joins them to whole bounds with named circuits.
`Witness` has the premises and the tests of the caller, and `RunsStatement` one path behind it, whose proof takes tables where one signature fits each message.
No path signs a file to the end, starts a party on an honestly signed file or has a corrupt machine. The search for coins leaves out the lattice problem of
ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses 11.7 bits at the
estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP estimate of 252.6
bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still leads, by 2.5 bits at
the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more challenges, which costs up to 8
further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). Read at one key among 2^15 machines, the terms of the KEM then
meet the key-only terms. -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.Making.Filed (Offer serve opening halting forging)
open MoulinMajority.Sessions (types)
variable {G : Setup} {α : Type}

/-- A call of the game on the code, the start of a new party on a key file under a known key, or the approval of a file on a report. -/
inductive Ask (G : Setup) | call (x : Call G)
  | join (i : Party G) (run p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (key known : KeyInfo) (report : Bytes) (σ : Sig)
  | approve (i : Party G) (run : ℕ) (r : Request (types G Unit)) (report : Bytes)
abbrev Ask.Reply : Ask G → Type | .call x => x.Reply | _ => Option (Said G)
def Ask.isOra : Ask G → Bool | .call x => x.isOra | _ => false
def Ask.starts : Ask G → Bool | .call x => x.makes | .join .. => true | _ => false
/-- The attacker in front of the caller gets the seeds and the hedges of corrupt machines. -/
abbrev Client (G : Setup) (α : Type) := (Party G → Option (Dig × Dig)) → Prog (Ask G) Ask.Reply α
variable (T : Site) (K : MoulinMajority.Kem)
/-- Each ask goes to the caller. Strings that are too long for the game on the code are refused. -/
def offer : (x : Ask G) → Prog (Offer T K G) Offer.Reply x.Reply
  | .call (.ora z) => .ask (.move (.oracle (.inl z))) .ret
  | .call (.fn f) => .ask (.move (.oracle (.inr (.inl f)))) .ret
  | .call (.key j) => .ask (.move (.ideal none j)) fun y => .ret (y.getD [])
  | .call (.step i run x) => if Short x then .ask (.move (.step i run x)) fun y => .ret (y.map (·.1)) else pure none
  | .join i run p task period seed key known report σ => if Short (G := G) (.inr (.open p task period seed (some key))) then
      .ask (.join i run p task period seed key known report σ) fun y => .ret (y.map (·.1)) else pure none
  | .approve i run r report => .ask (.approve i run r report) fun y => .ret (y.map (·.1))
/-- Each call of the caller goes to the game on the code. The caller makes none of the calls that get a fixed answer here. -/
def lower : (x : Threshold.Move (onBytes T K G)) → Prog (Call G) Call.Reply x.Reply
  | .oracle (.inl z) => .ask (.ora z) .ret
  | .oracle (.inr (.inl f)) => .ask (.fn f) .ret
  | .oracle (.inr (.inr z)) => pure (Making.Octet.law G (.inr (.inr z))).support_nonempty.some
  | .step i run x => .ask (.step i run x) fun y => .ret (y.map (·, []))
  | .ideal _ j => .ask (.key j) fun y => .ret (some y)
  | .corrupt _ => pure none
/-- The attacker behind the caller, in the game on the code. -/
def behind (B : Client G α) : Adversary G α := fun u => (opening >>= fun s => Prod.fst <$> ((B u).via (offer T K)).serve (serve false) s).via (lower T K)
/-- The same attacker in front of the caller on bytes. -/
def raised (B : Client G α) : Making.Filed.Client T K G α := fun y => (B fun i => (y.2 i).map fun s => (s.1.2.seed, s.1.1.1.2)).via (offer T K)

/-- What is won on the code with no clause on trust is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A, chance T K r forgedFree A ≤ reach T K forgedFree ((lift T K G _).run A)) ∧ (∀ A, chance T K r forgedHereFree A ≤ reach T K forgedHereFree ((lift T K G _).run A)) ∧
  ∀ A, chance T K r exposedFree A ≤ reach T K exposedFree ((lift T K G _).run A)
/-- Passed on to the game on bytes, the attacker behind the caller on the code is the one behind the caller on bytes. -/
def Lifts : Prop := ∀ (G : Setup) (T : Site) K (α : Type) (B : Client G α), (lift T K G α).run (behind T K B) = Making.Filed.behind (raised T K B)
/-- The step to bytes keeps calls, starts, messages and gains. -/
def Counts : Prop := ∀ (G : Setup) (T : Site) K (α : Type) (B : Client G α) n M S (v : Gains),
  ((∀ u, Law.Calls Ask.isOra (B u) n) → ∀ y, Law.Calls Offer.isOracle (raised T K B y) n) ∧ ((∀ u, Law.Calls Ask.starts (B u) S) → ∀ y, Law.Calls Offer.starts (raised T K B y) S) ∧
  (Sends Ask.isOra B M → Sends Offer.isOracle (raised T K B) M ∧ (v.Bounds Ask.isOra B → v.Bounds Offer.isOracle (raised T K B)) ∧ (v.Back Ask.isOra B → v.Back Offer.isOracle (raised T K B)))
/-- Behind the caller, a win on the code costs the win under the rule on starts, a forgery and a collision for the attacker that halts, and a win in the game with trust in the goal. -/
def Derives : Prop := ∀ (G : Setup) (T : Site) K r (blank : Filing) (v : Gains) (M : ℕ), Suits T G K → (∀ ρ, 0 < G.threshold ρ) →
  let A {α : Type} (B : Client G α) := Making.Filed.behind (raised T K B); let H {α : Type} (B : Client G α) := halting blank (raised T K B)
  let fit {α : Type} (B : Client G α) := v.Bounds Threshold.Move.isOracle (H B) ∧ Sends Threshold.Move.isOracle (H B) M
  let e {α : Type} (B : Client G α) := attain T K forgedHereFree (claiming (H B)) + v.collide 1 (M + 4) (1 / 2 ^ 512)
  (∀ B, fit B → chance T K r forgedFree (behind T K B) ≤ attain T K forgedFree (A B) + e B + reach T K forged (A B) ∧
    chance T K r forgedHereFree (behind T K B) ≤ attain T K forgedHereFree (A B) + e B + reach T K forgedHere (A B)) ∧
  ∀ B, fit B → chance T K r exposedFree (behind T K B) ≤ attain T K exposedFree (A B) + e B + reach T K (RealKem.exposed (wire G)) (A B)
/-- The bound of `OnBytes/Moves/Statement` on forgery, with a further term. -/
def trusting (win : Goal (layered (wire G)) Claim) (extra : ℝ) (n M S : ℕ) (A : Threshold.Adversary (onBytes T K G) Claim) : ℝ :=
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) + extra +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) win m S B + byteTerm K G (.counted n) M
/-- Its bound on keys and shares. -/
def keeping (pre : Bytes) (n M S : ℕ) (A : Threshold.Adversary (onBytes T K G) (Guess G)) : ℝ :=
  let m := M + G.n; let B := (relay T K G _).run A
  loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint (n + 4 * M + G.n + own G m) (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B + byteTerm K G (.counted n) M
/-- The whole bounds against a classical attacker with n calls, M messages and S starts: three bounds on bytes and a collision. -/
def Bounded : Prop := ∀ (G : Setup) (T : Site) K r (blank : Filing) n M S, let n' := n + 6 * M + G.n; let M' := M + G.n
  Suits T G K → T.Codes G → (∀ ρ, 0 < G.threshold ρ) → Fits G (n' + 4 * M' + G.n) (M' + G.n) →
  let A {α : Type} (B : Client G α) := Making.Filed.behind (raised T K B); let x : ℝ := checkError G + G.maxKeys / 2 ^ 146
  let fit {α : Type} (B : Client G α) := Sends Ask.isOra B M ∧ (∀ u, Law.Calls Ask.starts (B u) S) ∧ ∀ u, Law.Calls Ask.isOra (B u) n
  let e {α : Type} (B : Client G α) := forging T K forgedHere x n' M' S (claiming (halting blank (raised T K B))) + (Gains.counted n').collide 1 (M' + 4) (1 / 2 ^ 512)
  (∀ B, fit B → chance T K r forgedFree (behind T K B) ≤ forging T K forged 0 n' M' S (A B) + e B + trusting T K forged 0 n' M' S (A B) ∧
    chance T K r forgedHereFree (behind T K B) ≤ forging T K forgedHere x n' M' S (A B) + e B + trusting T K forgedHere x n' M' S (A B)) ∧
  ∀ B pre, fit B → chance T K r exposedFree (behind T K B) ≤ keeping T K pre n' M' S ((vet T K G _).run (A B)) + e B + keeping T K pre n' M' S (A B)
/-- For an attacker with calls in superposition, the two adversaries on bytes meet the premises of the bounds by gains, at more classical calls. -/
def Applies : Prop := ∀ (G : Setup) (T : Site) K (α : Type) (blank : Filing) n d h M S (B : Quantum.Attacker _ (Ask G) Ask.Reply α), B.Caps Ask.isOra 1 n d h → Sends Ask.isOra B.shadow M →
  (∀ u, Law.Calls Ask.starts (B.shadow u) S) → let o := Threshold.Move.isOracle (S := onBytes T K G); let v := Gains.quantum n d (h + (6 * M + G.n))
  let A := Making.Filed.behind (raised T K B.shadow); let H := halting blank (raised T K B.shadow)
  (v.Bounds o A ∧ v.Back o A ∧ Making.Paced A (M + G.n) S) ∧ v.Bounds o H ∧ v.Back o H ∧ Making.Paced H (M + G.n) S
end Refine.MoulinSealedBound.Moves.Filed
