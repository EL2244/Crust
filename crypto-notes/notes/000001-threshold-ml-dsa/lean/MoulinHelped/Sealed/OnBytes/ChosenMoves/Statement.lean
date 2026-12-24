import MoulinHelped.Sealed.OnBytes.ChosenMoves.Relay
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Under
import Common.Hops.Statement.Back
/-! # The sealed game of helped Moulin on bytes with chosen keys and resharing: the claims

The game is in `ChosenMoves/Game`. The forger and the two solvers of IND-CCA2 run the relay of `ChosenMoves/Relay` under the reduction and the solvers of `RealKem/Reduction`. The premises, the counts and the terms are those of
`RealKem/Statement`, whose limits hold here too: at most f static corruptions in each committee with f < T and 2 f < N ≤ 128, the small parameter set, at most 2^59 steps (reads of the directory among them) and 2^258 calls, and key-only forgery of stock ML-DSA-65
with t shown. At most 256 committees have members. Each refresh and each retry on new honest keys takes one, so this caps the life of all keys together. The relay adds one read of the directory for each machine, at most five calls for each step and three private calls for each call. It pays
for two masks on hashes of committees and tasks, for two machines with one key, and 2^-1900 for streams and pads whose words are spent. It needs that bytes list one committee alone (`OneCommittee`), which rests on 2 f < N. For ML-KEM two seeds give one key with a chance near 2^-256, which no
claim computes. The excuse asks for the same public key, so no second goal on approvals is needed.

*The chief limits.* The budget asks for a good signer in each batch, a good member in each key generation and a good old or new party in each resharing. It stands in the goal with the cap on identifiers of key generation (a value c of the set-up up to 2^23, which 2 (c + 1) steps pass) and the trust of new parties, and all range over all sessions of all keys. So one session with no good
party, about 2^24 steps at one honest machine, or one start of a new party on a public part that no honest party had stored ends all claims. One repeated seed
and period at each party that can be the good one of one session can do so, and at f = T - 1 four steps at one honest signer. `Unhit/Statement` takes the budget
out of the goal for runs with no copy and no repeated draw. No machine tests the trust or reads a key file. `Filed/CallerStatement` derives it from key files behind an ideal
caller, at a second bound on forgery and a collision. `Vetted/Statement` states the bounds where an ideal rule refuses such a start, and `Gate/Statement` bounds
a store that comes too early.
The cap on resharings stands in the goal too, but no premise and no term reads it, so it need not bind. A move needs no approval, so each key is as safe as the least committee of the set-up. Targets of moves lie within their bound f, so what an approval of a move guards is not tested. The specification moves no key without a key file. Machines here sign key files and read none, so no claim makes a history of the specification with a move a run of this game. One ciphertext to an honest party with two secrets, or two first bytes under one name, at an honest machine wins, also outside budget and caps. Size, failure rate and spread of the KEM are read at honest keys alone, and no claim computes the last two.
The forger and the solvers run the test of keys and encapsulation on strings of the adversary at no counted cost, so the terms are to be read for a KEM that is cheap on all strings and shows no honest secret there. The solvers decapsulate past 2^64 times, up to 2^77 among 2^15 machines. The hashes inside the KEM count as apart from Hash, XOF, PRF and H. No claim says which key users take or that all members stored. The claims of
`Sealed/Keys/Stored` on torn shares and of `Sealed/Keys/OneKey` are not carried over, so none shows that new shares fit, hold the true key or carry true tags. A
share modulo P is its 2,816 values for the key and a share modulo q its 1,280 values for s1, and each counts only whole. The other 3,096 and 1,328 values of a
stored share (the autocorrelation, the random element, the MAC key and the tags), which a move hands on, and the pair keys
are not named, where the specification calls the MAC key as secret as the signing key.

*Terms, by hand, at 2^59 steps.* The checks, the tag tests of key runs among them, cost 2^-329 for each run in `loss`. Lies in four rounds cost 2^-169, which is charged to all runs, and a step is charged up to 256 runs, so at least 2^-102 among 256 machines or more, beside 2^-110 for 2^23 keys. The first term m / 2^183 pays for the tests of a verdict in the game over ideal channels, and the same term among the added terms for
verdicts that are guessed before their context is closed: 2^-123 in all. Collisions of hashes are taken on 496 bits. With the masks they cost about 2^-239 at 2^128 classical calls and are void from about 2^247. S counts the starts of key runs and has no cap. With one challenge to a key for each start and private oracles free, a search for coins at work 2^128 gives the two advantages 2^-68 classically,
2^-34 in depth 2^32 and 2^-2 in depth 2^64 for S = 2^59, and 2^-96 and 2^-62 for S = 2^31. The solvers also carry the work of the relay, 2^151.3 blocks at 2^128 calls, which gives 2^-45 and 2^-11 for S = 2^59. The quantum figure takes the depth of the solvers as that of the adversary. The eight layers of their circuits for each layer make it 2^-8, and streams filled by prefix sums cost about one bit more. A pass in sequence over the 2^22 words of a stream, at one gate for a word, costs 13 bits in all, which voids the quantum bounds at S = 2^59, from about 2^158 in calls times depth. These bits also move the comparison with the lattice problem toward the search. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the adversary the search then gives 2^-38 and 2^-6, or 2^-20 and a void from about 2^145 in calls times depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The step to one key and one challenge costs a factor 2^75 among 256 machines and 2^82 among 2^15 (2^47 and 2^54 for S = 2^31) and has no circuit. Failures at the rate 2^-174.8 cost 2^-98.8 among 256 machines and 2^-91.8
among 2^15, and repeats 2^-101.8 and 2^-82.4 at a spread of 2^-255, each 2^28 times less for S = 2^31. The spread is a heuristic premise on ML-KEM, which
neither IND-CCA2 nor FIPS 203 gives. With the failure rate in its place repeats cost 2^-21.6 and 2^-2.2. So beside the key-only term those of the KEM lead at S
= 2^59, with a start at each step, and at S = 2^31 the term for runs leads below about 2^122 steps of classical work on the KEM by the search, or 2^110 by the
lattice estimate below. The key-only term is not computed. It is to be read for each key at the work of the forger, which holds that of the relay, and at 2^23
keys it leads. By the linear rule for lattice attacks in security/margins.md, a heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for
one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with the blocks of the relay, where it is void from about 2^139 calls. In the model
Core the last three figures are 2^-29.5, 2^-6.5 and 2^134.5. In the model Depth 2^40, whose depth counts gates and not layers of calls, it is about 2^-20 for
2^23
keys (2^-17 at eight calls for each call), and void from about 2^124 calls with the relay. The figures with the relay, and those at the work of the forger and the
solvers, take indexed tables and one pass over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair
or on a pad, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP
estimates, or 2^133 and 2^115 for one key). The reduction wraps the processes of a machine at each step (`giving`, `Books.mended`), so its work is cubic in the steps,
over 2^176 at 2^59 steps. This voids the sum from about 2^53 steps and the term of one key from about 2^60 at the core-SVP estimate of 181.0 bits, or from 2^47 and 2^55
at 164.3 bits with a quantum sieve (code/calc/security/resets-moulin-majority-work.py). The counts of steps take no call. At 2^128 calls the scans of its lists alone void
the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as
written, the tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. In the quantum bounds the terms
of the KEM lead below about
2^9 keys, with a start at each step.

*Work.* Calls are counted, and work is not, as in `OnBytes/Statement`: each call of XOF or PRF reads a private answer of 2^25 bytes or more, and the choice of
the point that an input names and the cut of
tasks and requests into parts have no code. `ChosenMoves/Algorithm` names the circuits of the forger, the finder and the solvers. No claim shows the step that signs with a found key to be a quantum algorithm, so the bound on secrets is
also stated from key recovery by the finder alone.

*Quantum figures, by hand.* Each call counts four times, and the term for key-only forgery is to be read at eight calls of H for each call in superposition. At 2^128 calls in 2^32 layers the root term is at least 2^-45, so each chance up to 2^-90 meets the bounds. They are empty once calls times layers reach 2^250. The key-only term ends them first: a generic search among the 2^225 challenges of ML-DSA-65, at eight calls in eight layers and 2^23 keys, gives it about 2^-34 at 2^128 calls in 2^32 layers and 1 at 2^194 in calls times layers. The masks cost about 2^-106 at 2^128
calls in superposition and are void from about 2^163. Collisions cost at least 2^-103 at 2^128 classical calls and are void from about 2^162.

*Witnesses.* `ChosenMoves/Witness` shows that the premises can be met by three committees of 128 with T = 64 and 63 corrupt members in each, that each party of a resharing takes bytes with chosen keys, and that false keys and hashes are refused. `Witness/LimitsStatement` has full sizes and the cost of
three limits, `Witness/StartsStatement` the starts on chosen keys, and `Witness/PartnerStatement` the steps toward a corrupt partner. `Witness/StoresStatement` has a run of six honest machines that makes a key and moves it through both tag tests, `Witness/LastStatement` the byte after its last reply, `Witness/BesideStatement` a move to a
committee with a corrupt member and a chosen key, on a path that tests no pair key, and `Witness/Signing/Statement` a run from a key generation to a signature, with no move. `Witness/After/Statement` has a run that makes a key, moves it and signs at the new committee, with no helper, and `Witness/After/TestStatement` a control on the tag test of the move. In these runs all parties deal and tags and most hashes are 0, and only the set-up of the run with no move is shown to meet `Fits`. Pair keys of honest parties are 0 and pads do not depend on the key, so `Witness/ReadsStatement` reads the key of a pad on single steps. All dealt values of each move are 0, so its coin is 0 and its tag test reads no block and no tag. No run moves a key from fewer than all old parties, at f = T - 1 or beside a corrupt old party, so the case that the test is for has no run (`Witness/FewStatement` shows that the game admits it), and no control tests the tags of rounds 5 and 6. No run feeds a copy, so the budget beside a fork, the counts of forks and the erasure are tested on no run. No run moves a key twice, or makes a key or signs beside a
corrupt member. `Witness/FileStatement` has a run that signs a key file after a key generation. `ChosenMoves/Forks` counts corrupt and forked parties together.
The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each
classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits
sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In
depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up
to 2^8 times more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Finset MoulinMajority
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

/-- The bytes that the proof gives to committees with members differ. -/
def Site.Codes (T : Site) (G : Setup) : Prop := Set.InjOn T.index {ρ | (G.members ρ).Nonempty}
/-- Public keys have 1,568 bytes. -/
def Even (K : MoulinHelped.Kem) : Prop := ∀ x, (K.gen x).1.length = 1568
/-- The chance that two seeds give one public key. -/
def sameKey (K : MoulinHelped.Kem) : ℝ := ((unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1}).toReal
/-- The terms of the step to bytes, for an adversary with the gains v and M steps. -/
def byteTerm (K : MoulinHelped.Kem) (G : Setup) (v : Gains) (M : ℕ) : ℝ := 2 * v.factor 1 (8 * M) (2 ^ 496) + G.n ^ 2 * sameKey K + 1 / 2 ^ 1900
/-- The starts of key generation and resharing. -/
def keyStart : Threshold.Move (onBytes K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] ∈ [[1], [3]]
  | _ => false
/-- At most M steps, of which at most S start a key run. -/
def Paced (A : Threshold.Adversary (onBytes K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (K : MoulinHelped.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start K G) (Threshold.Move (onBytes K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 5 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run A
  reach K forged A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Attacker K G Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K forged A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n M S pre A, Sized K → Even K → T.Codes G → Fits G (n + 5 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run A
  reach K (exposed (wire K G)) A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.counted n) M
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S pre (A : Attacker K G (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K (exposed (wire K G)) A.shadow) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K forged A) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S pre (A : Threshold.Adversary (onBytes K G) (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K (exposed (wire K G)) A) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The quantum claim on keys and shares from recovery of the key by the finder alone, for each such program. -/
def SecretByFinder : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K (exposed (wire K G)) A) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire K G)).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The same against calls in superposition. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) n d h M S (A : Attacker K G (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K (exposed (wire K G)) A.shadow) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire K G)).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The relay answers a call by one call below and three private calls at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 4 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 3) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (5 * M) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 5 * M))
/-- Where the keys of honest machines differ, bytes list one committee at most. -/
def OneCommittee : Prop := ∀ (G : Setup) (pk : Party G → Bytes) y ρ ρ', G.Ok → Set.InjOn pk {j | j ∉ G.corrupt} → Lists pk y ρ → Lists pk y ρ' → ρ = ρ'
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (v : Gains) M, G.Ok → Even K → T.Codes G →
  (∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach K forged A ≤ RealKem.forgery K (wire K G) ((relay T K G _).run A) + byteTerm K G v M) ∧
  ∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach K (exposed (wire K G)) A ≤ RealKem.exposure K (wire K G) ((relay T K G _).run A) + byteTerm K G v M
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
