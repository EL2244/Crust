import MoulinMajority.Sealed.OnBytes.Moves.Relay
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.OwnKey.Statement
import Common.Hops.Statement.Back
/-! # The sealed game on bytes with key generation and resharing: the claims

The game is in `Moves/Game`. The forger and the two solvers of IND-CCA2 run the relay of `Moves/Relay` under the reduction and the solvers of `RealKem/Reduction`. The premises, the counts and the
terms are those of `RealKem/Statement` and `RealKem/OwnKey`, whose limits hold here too. At most 256 committees have members. The specification spends a description on each refresh and on each retry after a store, so this caps the life of all keys together. The relay adds one read of the directory and one call for each machine, at most four
calls for each step, and two private calls for each call. It pays for the mask on hashes of tasks, a term like that for collisions on 496 bits, for two machines with one key, for two committees
with one hash, and 2^-1900 for streams whose words are spent. The term for the mask has no depth in it. It is about 2^-107 at 2^128 calls in superposition and void from about 2^164 calls of either kind, and its
classical form is about 2^-241 at 2^128 calls and void from 2^248, so the floors of `RealKem/Statement` fall to these (by hand). For ML-KEM two seeds give one key with a chance near 2^-256, which no claim computes.

The chief limits. The budget, the cap of 2^23 identifiers of key generation and the trust of new parties stand in the goal and range over all sessions of all keys. So one session with no good party, about
2^24 steps at one honest machine, or one start of a new party on a public part that no honest party had stored ends all claims. No machine tests this trust,
`Moves/Vetted` has the bounds where an ideal test refuses such a start, and `Moves/Filed` those behind an ideal caller that reads key files. `Sealed/Keys/Layer`
has no such premise. Theorem B of proofs/resets-moulin-majority.md keeps it, Theorem 1 of proofs/adaptive-late-committees.md drops it without the layer, and
Theorem 7.1 (b) of proofs/second-committees.md drops it for agreed moves. The first of these files counts the budget key by key and allows 2^90 KEM keys,
against 2^15 machines here.
The cap on resharings stands in the goal too, but no premise and no term reads it, so it need not bind.
A move goes to a committee of the set-up alone and needs no approval there, so approvals of any committee to which the network moved the key excuse a message, each key is as safe as the least committee, and a key may move back. `Moves/Gate` ties each store to five steps of each honest party of its run. One ciphertext with two secrets, or two first bytes under one name, at
an honest machine wins, also outside budget and caps. The terms of the KEM hold its failure rate and its spread, which no claim computes. The solvers decapsulate
past 2^64 times, up to 2^77 among 2^15 machines. The hashes inside the KEM count as apart from Hash, XOF, PRF and H. No claim says which key users take or that all members stored, and none on torn shares is carried over.
Calls are counted, and work is not, as in `OnBytes/Keys/Statement`. The figures below at the work of the forger and the solvers take indexed tables, a form that
is not written, and for calls in superposition these tables lie in quantum-accessible memory. `Moves/Algorithm` names the circuits of the forger, the finder and
the solvers. Each call counts three times in the quantum bounds, so each chance
up to about 2^-90 meets them at 2^128 calls in 2^32 layers, and their number terms are empty once calls times layers reach about 2^250 (by hand).

*The terms that lead.* S has no cap. With a start at each of 2^59 steps, a generic search for coins at work 2^128 gives about 2^-68 classically and 2^-34 in depth 2^32, and the quantum bounds are void once its work times its depth reaches 2^194 (by hand).
The term of the KEM is then at least 2^-84 among 2^15 machines for each KEM, and 2^-112 at 2^31 starts (`Witness/LimitsStatement`). By hand, at a failure rate of 2^-175 and a spread of 2^-256, failures and repeats cost about 2^-99 among 256 machines and 2^-83 among 2^15 (2^-82.4 at the rates 2^-174 and 2^-255), the step to one key and one
challenge costs a factor 2^75 or 2^82 and has no circuit, and 2^23 keys cost 2^-110.
At the work of the solvers, which carry the 2^151.3 blocks of the relay at 2^128 calls, the search for coins gives about 2^-45 classically and 2^-11 in depth 2^32. The quantum figure takes the depth of the solvers as that of the adversary. The six layers of their circuits for each layer make it 2^-8, and streams filled by prefix sums cost about one bit more. A pass in sequence over the 2^22 words of a stream, at one gate for a word, costs 13 bits in all, which voids the quantum bounds with a start at each step, from about 2^158 in calls times depth. These bits also move the comparison with the lattice problem toward the search. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the adversary the search then gives 2^-38 and 2^-6, or 2^-20 and a void from about 2^145 in calls times depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). Read at one key of ML-KEM, the search gives 2^-29 among 256 machines and 2^-22 among 2^15
classically, and the quantum bounds are then void in depth 2^32, or 2^-23 to 2^-16 at 2^31 starts (2^-20 to 2^-13 in six layers for each layer, and 2^-10 to 2^-3 with the pass in sequence). The key-only term is not computed. It is to be read for each
key at the work of the forger, which holds that of the relay, and at 2^23 keys it leads. By the linear rule for lattice attacks in security/margins.md, a
heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with
the 2^151.3 blocks of the relay. Over 2^23 keys it is void from about 2^162 calls, or 2^139 with the relay. In the model Core these four figures over 2^23 keys
are 2^-30, 2^-6.5, 2^157 and 2^134. In the model Depth 2^40, whose depth counts gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-17 at six
calls for each call), and void from about 2^147 calls, or 2^124 with the relay. These figures, and those at the work of the solvers, also take one pass over each stream. As written the
relay alone takes over 2^47 steps for a call on a stream of a pair, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls
and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or 2^133 and 2^115 for one key). The reduction wraps its processes and scans its lists at each step
like that of `OnBytes/Reduction`, which takes over 2^176 steps at 2^59 steps of the adversary, by hand, and so voids such a sum from about 2^53 steps at the core-SVP
estimate of 181.0 bits and from about 2^47 at 164.3 bits with a quantum sieve. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum
from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as written,
the tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. A generic search alone gives about 2^-34.6
for the key-only
term over 2^23 keys in depth 2^32, at six calls in six layers for each call and with no start needed, void once calls times layers reach about 2^194.7, and 2^-72
classically. The spread is a heuristic
premise on ML-KEM, which neither IND-CCA2 nor FIPS 203
gives, and 2^-256 is its least value. With the failure rate 2^-174.8 in its place, repeats cost 2^-21.6 among 256 machines and 2^-2.2 among 2^15, or 2^-30 there at 2^31 starts (all by hand).

*Witnesses.* `Moves/Witness` shows that the premises can be met at threshold 3, that the parts of each fit task are read, and that the bytes of a resharing give the order to start. `Witness/LimitsStatement` adds the order for a plain batch, full sizes and the cost of three limits.
`Witness/StoresStatement` has one run of six honest machines on bytes that makes a key and moves it. It reads no share. `Witness/SignsStatement` goes on to a
batch and a signature under the key 0, and `Witness/FileStatement` to round 1 of a phase for a key file. `Witness/KeepsStatement` moves a key other than 0, and
`Witness/LastStatement` shows the byte after the last reply. No run with a corrupt machine is shown. `Moves/Forks` counts corrupt and forked parties together.
The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each
classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits
sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In
depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up
to 2^8 times more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold Finset
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- Committees have 96 free bytes, and the bytes that the proof gives to committees with members differ. -/
def Site.Codes (T : Site) (G : Setup) : Prop := (∀ ρ, (T.context ρ).length = 96) ∧ Set.InjOn T.index {ρ | (G.members ρ).Nonempty}
/-- Public keys have 1,568 bytes. -/
def Even (K : MoulinMajority.Kem) : Prop := ∀ x, (K.gen x).1.length = 1568
/-- The chance that two seeds give one public key. -/
def sameKey (K : MoulinMajority.Kem) : ℝ := ((unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1}).toReal
/-- The terms of the step to bytes, for an adversary with the gains v and M steps. -/
def byteTerm (K : MoulinMajority.Kem) (G : Setup) (v : Gains) (M : ℕ) : ℝ := v.factor 1 (4 * M) (2 ^ 496) + G.n ^ 2 * (sameKey K + 1 / 2 ^ 512) + 1 / 2 ^ 1900
/-- The starts of key generation and resharing. -/
def keyStart : Threshold.Move (onBytes T K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] ∈ [[1], [3]]
  | _ => false
/-- At most M steps, reads of the directory and requests to corrupt together, of which at most S ask to start a key run, refused ones included. -/
def Paced (A : Threshold.Adversary (onBytes T K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start T K G) (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  reach T K forged A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forged A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Forgery where an approval excuses a message under its own public key alone. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  reach T K forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.counted n) M
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S pre A, Sized K → Even K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run A
  reach T K (exposed (wire G)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.counted n) M
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Attacker T K G (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K (exposed (wire G)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forged A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- The same under the key's own approvals. -/
def UnforgeableHereBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forgedHere A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K (exposed (wire G)) A) (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire G) (exposed (wire G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The relay answers a call by one call below and two private calls at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 3 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 2) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M + G.n) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 4 * M + G.n))
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (v : Gains) M, G.Ok → Even K → T.Codes G →
  (∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach T K forged A ≤ RealKem.forgery K (wire G) ((relay T K G _).run A) + byteTerm K G v M ∧
    reach T K forgedHere A ≤ RealKem.forgeryHere K (wire G) ((relay T K G _).run A) + byteTerm K G v M) ∧
  ∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach T K (exposed (wire G)) A ≤ RealKem.exposure K (wire G) ((relay T K G _).run A) + byteTerm K G v M
end MoulinMajority.Sealed.OnBytes.Moves.Making
