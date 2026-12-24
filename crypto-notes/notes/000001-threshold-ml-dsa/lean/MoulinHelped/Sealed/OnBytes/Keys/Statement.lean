import MoulinHelped.Sealed.OnBytes.Keys.Relay
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Under
import Common.Hops.Statement.Back
/-! # The sealed game of helped Moulin on bytes with key generation: the claims

The game is in `Keys/Game`. The forger and the two solvers of IND-CCA2 run the relay of `Keys/Relay` under the reduction and the solvers of `RealKem/Reduction`. The premises, the counts and the terms are those of
`RealKem/Statement`, whose limits hold here too: at most f static corruptions in each committee with f < T and 2 f < N ≤ 128, the small parameter set, at most 2^59 steps (reads of the directory among them) and 2^258 calls, and key-only forgery of stock ML-DSA-65
with t shown. The relay adds one read of the directory for each machine, at most four calls for each step, one private call for each call, and 2^-1900 for streams and pads whose words are spent. The excuse asks for the same
public key, so no second goal on approvals is needed.

*The chief limits.* The budget asks for a good signer in each batch and a good member in each key generation. It stands in the goal with the cap on identifiers of key generation (a value c of the set-up up to 2^23, which 2 (c + 1) steps pass), and both range over all sessions of all keys. So
one session with no good party, or about 2^24 steps at one honest machine, end all claims. One repeated seed and period at each honest signer of a batch or at each honest member of a key generation can do so, and at f = T - 1 four steps at one honest signer. No claim bounds the chance of such a break with sound seeds and no copies. One ciphertext with two secrets at an honest machine wins, also outside budget and caps. The terms of the KEM hold its failure rate and its
spread, which no claim computes. The solvers decapsulate past 2^64 times, since the game forms a pair key at each use where the code stores it. The hashes inside the KEM count as apart from Hash, XOF, PRF and H. With no report,
no claim says which key users take or that all members stored. The claims of `Sealed/Keys/Stored` on torn shares and of `Sealed/Keys/OneKey` are not carried over, and none shows that stored tags are true or that the key is valid. A share modulo P is its 2,816 values for the key and
a share modulo q its 1,280 values for s1, and each counts only whole. The other 3,096 and 1,328 values of a stored share (the autocorrelation, the random
element, the MAC key and the tags) and the pair keys are not named, so the bounds do not prepare a later resharing.

*Terms, by hand, for 128 machines that are all members, at 2^59 steps.* Machines outside the committee raise most terms. A run costs 2^-329 for the checks, the tag test among them, and 2^-169 for lies in four rounds, which is charged to all runs, both in `loss`, and a step is charged up to 128 runs (256 among more machines), so at least 2^-103, beside 2^-110 for 2^23 keys. The first term m / 2^183 pays for the tests of a
verdict in the game over ideal channels, each one guess at 8 values modulo q, and the same term among the added terms for verdicts that are guessed before their context is closed: 2^-123 in all. S counts the starts of key generation and has no cap. With
one challenge to a key for each start and private oracles free, a search for coins at work 2^128 gives the two advantages 2^-68 classically, 2^-34 in depth 2^32 and 2^-2 in depth 2^64 for S = 2^59, and 2^-96 and 2^-62 for S = 2^31.
The solvers also carry the work of the relay, which raises these figures by up to 2^23 at the depth of the adversary (`Keys/Algorithm` prices the depth of the solvers, also with a pass in sequence). As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). Failures at the rate 2^-174.8 cost 2^-99.8 and 2^-127.8, and repeats 2^-104 and 2^-132 at a spread of 2^-255, which is a
heuristic premise. So beside the key-only term those of the KEM lead at S = 2^59, with a start at each step, and at S = 2^31 the term for runs leads below about 2^121 steps of classical work on the KEM by the search, or 2^109 by the lattice estimate below. The key-only term is not computed. It is to be read
for each key at the work of the forger, which holds that of the relay, and at 2^23 keys it leads. By the linear rule for lattice attacks in security/margins.md,
a heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and
2^-11 with the blocks of the relay, where it is void from about 2^139 calls. In the model Core the last three figures are 2^-29.5, 2^-6.5 and 2^134.5. In the
model
Depth 2^40, whose depth counts gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-18 at four calls for each call), and void from about 2^124
calls with the relay. The figures with the relay, and those at the work of the forger and the solvers,
take indexed tables and one pass over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair or on a
pad, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or
2^133 and 2^115 for one key). The reduction wraps the processes of a machine at each step (`giving`, `Books.mended`), so its work is cubic in the steps, over 2^176 at
2^59 steps. This voids the sum
from about 2^53 steps and the term of one key from about 2^60 at the core-SVP estimate of 181.0 bits, or from 2^47 and 2^55 at 164.3 bits with a quantum sieve
(code/calc/security/resets-moulin-majority-work.py). The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and
the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as written, the tables of these
oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. In the quantum bounds the terms of the KEM lead below about
2^9 keys,
with a start at each step.

*Work.* Calls are counted, and work is not, as in `OnBytes/Statement`: each call of XOF or PRF reads a private answer of 2^25 bytes or more, and the choice of
the point that an input names and the cut of
tasks and requests into parts have no code. `Keys/Algorithm` names the circuits of the forger, the finder and the solvers. No claim shows the step that signs with a found key to be a quantum algorithm, so the bound on secrets is
also stated from key recovery by the finder alone.

*Quantum figures, by hand.* Each call counts twice. At 2^128 calls in 2^32 layers the root term is at least 2^-45.5, so each chance up to 2^-91 meets the bounds. They are empty once calls times layers
reach 2^251, or from about 2^168.3 classical calls for forgeries and 2^168.7 for secrets. The key-only term ends them first: a generic search among the 2^225 challenges of ML-DSA-65, at four calls in four layers and 2^23 keys, gives it about 2^-36 at 2^128 calls in 2^32 layers and 1 at 2^196 in calls times layers. The classical bounds are empty from about 2^255 calls.

*Witnesses.* `OnBytes/Keys/Witness` and `Witness/FullStatement` show that the premises can be met among 128 members with T = 64 and 63 corrupt. `Witness/StoresStatement` has a run on bytes to stored shares, and `Witness/SignsStatement` goes on to a signature. Both have
three honest machines at T = 2, all of them dealers, with the key and the tags 0, and their set-up meets `Fits` at 2^59 - 3 steps. No run has a corrupt machine or a member that does not deal, and none tests the sign of the late pad. Pair keys, ciphertexts and wide integers are 0, pads do not depend on the key and all contexts of a batch are equal, so `Witness/ReadsStatement` reads the key of a pad on single steps. No run feeds a copy, so the budget beside a fork, both counts of forks and the erasure are tested on no run here.
`Witness/TestStatement` has a control on the tag test, `Witness/WonStatement` a run that wins the goal on forgery, and `Witness/MoreStatement` the late pad, the
premises at 2^59 - 128 steps and a named share that wins the goal on secrets. `Keys/Forks` counts corrupt and forked parties together. The search for coins
leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of
the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at
the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the
search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times
more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Common Common.Threshold Finset MoulinMajority
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

/-- The starts of key generation. -/
def keyStart : Threshold.Move (onBytes T K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] = [1]
  | _ => false
/-- At most M steps, of which at most S start a key generation. -/
def Paced (A : Threshold.Adversary (onBytes T K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (T : Site) (K : MoulinHelped.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start T K G) (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n M S A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K forged A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Attacker T K G Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forged A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n M S pre A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K (exposed T.wire) A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S pre (A : Attacker T K G (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K (exposed T.wire) A.shadow) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forged A) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K T.wire forged m S B + 1 / 2 ^ 1900)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S pre (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K (exposed T.wire) A) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The quantum claim on keys and shares from recovery of the key by the finder alone, for each such program. -/
def SecretByFinder : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K (exposed T.wire) A) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K T.wire).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The same against calls in superposition. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Attacker T K G (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K (exposed T.wire) A.shadow) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K T.wire).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K T.wire (exposed T.wire) m S B + 1 / 2 ^ 1900)
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 4 * M))
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem), G.Ok →
  (∀ A, reach T K forged A ≤ RealKem.forgery K T.wire ((relay T K G _).run A) + 1 / 2 ^ 1900) ∧
  ∀ A, reach T K (exposed T.wire) A ≤ RealKem.exposure K T.wire ((relay T K G _).run A) + 1 / 2 ^ 1900
end MoulinHelped.Sealed.OnBytes.Keys.Making
