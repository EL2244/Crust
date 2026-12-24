import MoulinMajority.Sealed.OnBytes.Keys.Relay
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.OwnKey.Statement
import Common.Hops.Statement.Back
/-! # The sealed game on bytes with key generation: the claims

The game is in `Keys/Game`. The forger and the two solvers of IND-CCA2 run the relay of `Keys/Relay` under the reduction and the solvers of `RealKem/Reduction`. The premises, the
counts and the terms are those of `RealKem/Statement` and `RealKem/OwnKey`, whose limits hold here too. The relay adds one read of the directory for each machine, at most four
calls for each step, one private call for each call, and 2^-1900 for streams whose words are spent.

The chief limits that carry over. The budget and the cap of 2^23 identifiers of key generation stand in the goal and range over all sessions of all keys, so one session with no good
party, or about 2^24 steps at one honest machine, end all claims. One ciphertext with two secrets at an honest machine wins, also outside budget and caps. S has no cap, so a search for coins leads the terms beside the key-only term, with about
2^-35 for each advantage at 2^59 steps and 2^128 quantum steps in depth 2^32 (by hand, and more with the work of the relay, as `Keys/Algorithm` says). The terms of the KEM hold its failure rate and its spread, which no claim computes. The solvers
decapsulate past 2^64 times, since the game forms a pair key at each use where the code stores it. The hashes inside the KEM count as apart from Hash, XOF, PRF and H. With no
report, no claim says which key users take or that all members stored, and no claim on torn shares is carried over.

*Work.* Calls are counted, and work is not, as in `OnBytes/Statement`: each call of XOF or PRF reads a private answer of 2^25 bytes or more, and the choice of
the point that an input names and the cut of
tasks and requests into parts have no code. `Keys/Algorithm` names the circuits of the forger, the finder and the solvers.

*Figures by hand.* Each call counts twice in the quantum bounds. At 2^128 calls in 2^32 layers the root term is at least 2^-45.5, so each chance up to 2^-91 meets them. They are empty once calls times layers
reach 2^251, or from about 2^168.3 classical calls for forgeries and 2^168.7 for secrets. The key-only term is not computed. It is to be read for each key at
the work of the forger, which holds that of the relay, and at 2^23 keys it leads. By the linear rule for lattice attacks in security/margins.md, a heuristic,
in the model Gates with a call as 2^18 gates, it is about 2^-58 for one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with the
2^151.3 blocks of the relay. Over 2^23 keys it is void from about 2^162 calls, or 2^139 with the relay. In the model Core these four figures over 2^23 keys are
2^-30, 2^-6.5, 2^157 and 2^134. In the model Depth 2^40, whose depth counts gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-18 at four calls
for each call), and void from about 2^147 calls, or 2^124 with the relay. These figures, and those at the work of the solvers, take indexed tables and one pass
over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair, which at one gate a step voids
the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or 2^133 and 2^115 for one key). The
reduction wraps its processes and scans its lists at each step like that of `OnBytes/Reduction`, which takes over 2^176 steps at 2^59 steps of the adversary, by hand, and
so voids such a sum from about 2^53 steps at the core-SVP estimate of 181.0 bits and from about 2^47 at 164.3 bits with a quantum sieve. The counts of steps take no call.
At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in
superposition), with private oracles free. Read as written, the tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about
2^91, with no step. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). A generic search
alone gives about 2^-36 for the key-only term over 2^23 keys in depth 2^32, at four calls in four
layers for each call and with no start needed, void once calls times layers reach about 2^196, and 2^-73 classically. The classical bounds are empty from about
2^255 calls. With a start at each of 2^59 steps and a generic search for coins at work 2^128, the
two advantages are about 2^-68 classically, 2^-34 in depth 2^32 and 2^-2 in depth 2^64. At 2^54 steps among 128 members the classical terms beside `loss` and the two advantages are at most 2^-103, at a failure rate of 2^-174 and a
spread of 2^-255, which is a heuristic figure.

*Witnesses.* `OnBytes/Keys/Witness` shows that the premises can be met and that a key
generation starts, and `Witness/StoresStatement` has one run of three honest machines on bytes that ends in stored shares. `Witness/SignsStatement` goes on from there to a signature. No run separates the two goals on forgery. Neither run has a corrupt machine, and their set-up meets `Fits` at no count that the bounds ask. The first reads no word that a
machine sends, and `Met` has threshold 3 and no corrupt member. `Keys/Forks` counts corrupt and forked parties together. The search for coins leaves out the
lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses
11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP
estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still
leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more
challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Common Common.Threshold Finset
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- The starts of key generation. -/
def keyStart : Threshold.Move (onBytes T K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] = [1]
  | _ => false
/-- At most M steps, reads of the directory and requests to corrupt together, of which at most S ask to start a key generation, refused ones included. -/
def Paced (A : Threshold.Adversary (onBytes T K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start T K G) (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K forged A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forged A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900)
/-- Forgery where an approval excuses a message under its own public key alone. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S pre A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K (exposed T.wire) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Attacker T K G (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K (exposed T.wire) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forged A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900)
/-- The same under the key's own approvals. -/
def UnforgeableHereBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forgedHere A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K (exposed T.wire) A) (loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 4 * M))
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Ok →
  (∀ A, reach T K forged A ≤ RealKem.forgery K T.wire ((relay T K G _).run A) + 1 / 2 ^ 1900) ∧
  (∀ A, reach T K forgedHere A ≤ RealKem.forgeryHere K T.wire ((relay T K G _).run A) + 1 / 2 ^ 1900) ∧
  ∀ A, reach T K (exposed T.wire) A ≤ RealKem.exposure K T.wire ((relay T K G _).run A) + 1 / 2 ^ 1900
end MoulinMajority.Sealed.OnBytes.Keys.Making
