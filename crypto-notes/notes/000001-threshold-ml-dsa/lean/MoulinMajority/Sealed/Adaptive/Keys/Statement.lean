import MoulinMajority.Sealed.Adaptive.Keys.Solver
import MoulinMajority.Sealed.Adaptive.Late.Statement
import MoulinMajority.Adaptive.OnBytes.Statement
/-! # Key runs under the sealed layer with falls and a real KEM: the claims for classical calls

The scheme, its budget and its goals are in `Keys/Layer`, the reduction in `Keys/Reduction`, and the code of the solver against the KEM in `Keys/Solver`. A fall is an adaptive corruption. While at most
f = (T - 1) / 2 members of each committee fall, each session has an eligible party that never falls and whose steps lie on one line, and the caps hold, a forgery costs one key-only forgery of stock ML-DSA-65 with t shown for each key, as in
`Late/Statement`, the terms of the layer and the terms of the KEM. A key or a share costs one such forgery too, by a forger that signs a random message with the found key. Signing fails with chance at most 2^-171, and this bound
has no term for two messages with one μ. This is the part of Theorem E of proofs/resets-moulin-majority.md on forgery and secrecy, for key generation, resharing, batches and six-round phases, in a weaker form. It holds
only for plays in which all committees keep their bounds and all sessions have such a party, so that all keys stay covered, since rule 10 there, which gives up one key alone, is missing. No set of parties and no good party is guessed. The forms from EUF-CMA of the stock signer and from MLWE and SelfTargetMSIS are
absent. `Late/Statement` has them for the game below, and no claim joins them. `Keys/Quantum` has the claims for calls in superposition. All figures below are by hand.

*Programmed oracles.* All oracles are random, and the reductions program some of them. This is why the layer adds no term for falls. Beside what `Sealed/Adaptive/Statement` lists, a fall sets after their use the values under the pair keys
of the fallen machine, the streams under its run keys of key runs, the streams behind its wide integers and the coins of its ciphertexts, and calls of the PRF under a shown secret of the KEM are led to a private table. The KEM calls none of
the oracles. For ML-KEM this is a heuristic. Its G is SHA3-512, as the Hash of the specification is. Its SampleNTT reads SHAKE128 on 34 bytes, as ExpandA does, and its J and PRF are SHAKE256, as H is, which the solvers program. That the
inputs lie apart is part of the heuristic.

*Counts.* M counts all steps of the adversary: approvals, starts, copies, inputs, falls and reads of the directory. Each is charged one batch, 32 attempts and up to 256 parts in runs, so the caps allow at most
2^59 steps, where proofs/resets-moulin-majority.md allows 2^79 messages. Calls of H and acts in the game are counted in sum over the game, since one fall can
cost calls in proportion to all steps before it. The terms grow with the number of all
machines, which only the premise of at most 2^258 calls in all caps. At 2^59 steps this cap lies at about 2^185 machines, and the term for equal secrets passes 1 from about 2^98 machines on.

*The terms of the KEM.* The set P of ordered pairs and the number r are a premise on the adversary. A start needs no approval here, and no party counts starts. Approvals would not give the premise under copies, since a copy that is taken
after an approval and before the draw resumes at will on fresh draws. So only M bounds r. The number r bounds the requests to start a key run at one machine on each path, also those that are refused, that repeat a draw or that go to a
fallen machine, and P holds the pairs toward fallen partners too. Theorem E counts distinct ciphertexts to one key. There are m = r · #P places, made or not.
The bound holds the failure rate times m, the rate of two equal ciphertexts times
m^2, and for each pair an advantage in IND-CCA2 with one key and r challenges and the guess 4 c / 2^256 at c calls. No claim computes a rate or an advantage for ML-KEM. The premise on 1,568 bytes ranges over all byte strings as public keys.
Take one committee of 128 with all 2^14 pairs, 2^128 calls, failures at 2^-174.8, equal ciphertexts at 2^-256, which is a heuristic, and a search on the 32 bytes of coins, at 2^-128 for each place. Then the advantages and guesses sum to
2^-111.7 at r = 1 and 2^-91 at r = 2^23, which rest on the bare premise, and to 2^-55 at r = M = 2^59, which each adversary meets. Failures cost 2^-160.8, 2^-137.8 and 2^-101.8, and repeats 2^-228, 2^-182 and 2^-110. These terms lead those
of the layer. The guesses alone pass 1 from 2^240 calls, the search from 2^242, 2^219 and 2^183 trials, and repeats from 2^128 places, which 2^35 machines reach at r = 2^59. Work on the KEM is free code, so it passes into all solvers as
work of the adversary. The search leaves out the lattice problem, which leads it (below).

The game of the solver has two phases and decapsulates a ciphertext until it is given as a challenge. `Adaptive/OnBytes/Single` bounds its advantage by r advantages with one challenge. `MoulinMajority/StandardKem` leads on to the usual
game under a heuristic premise on the spread of ciphertexts, at the count of Decaps times the spread for each place (2^-174, 2^-151 and 2^-115 in all at 2^59 steps and a spread of 2^-255). No claim joins these steps. The solver calls
Encaps and Decaps at most 2^8 M times, which passes the usual cap of 2^64 for one key from 2^56 steps on.

*The work of the solver against the KEM.* The figures above take 2^128 calls as 2^128 trials of the search. The solver answers each call whole, and no claim counts its work or its other calls. Take 2^18 steps for a trial, which is
one permutation, 2^40 steps for a call on streams and 2^36 for a call of the PRF. With indexed tables 2^-111.7, 2^-91 and 2^-55 become 2^-92, 2^-69 and 2^-33 for calls on streams, and 2^-96, 2^-73 and 2^-37 for calls of the PRF.
As written they are 2^-73, by a scan of 2^59 shown draws for each call, 2^-36, by the search among shown ciphertexts that `Keys/Algorithm/Statement` prices, and void. The last is void from about 2^70 calls on (the solver's own searches give 2^-17.5 at r = 2^51 and 2^-9.5 at r = M with no call), and
would be 2^-7 if this search did not index a list inside its scan. At 2^128 calls on streams the sum for ML-DSA below is void too, so these figures stand at a setting where the whole bound may say nothing.

*The lattice problem.* The search prices a ciphertext at 2^274 steps. The core-SVP estimate for ML-KEM-1024 is 252.6 bits (security/margins.md, Table 2), in the model in which ML-DSA-65 has the 181.0 bits that are used below. Read the
same work against it, with a step as one unit and one advantage for each place. This reading is a convention too, and at equal work it leads by 21.4 bits. At r = M the advantages and guesses are then 2^-33.6 with a call as one trial,
2^-15.6 for calls of the PRF and 2^-11.6 for calls on streams, void from 2^139.6 such calls on, and void as written with no call. At r = 2^23 they are 2^-69.6, 2^-51.6, 2^-47.6 and 2^-15 as written, and at r = 1 they are 2^-92.6,
2^-74.6, 2^-70.6 and 2^-51.6. The rough setting of the estimator gives 241.8 bits, at the same 181.0 for ML-DSA-65, and each figure loses 10.8 bits more. At 262.3 bits in gates the lattice problem leads the search by 11.7 bits.

*The other terms.* The error of the check is at most 2^-202 for each part in a run at 128 parties, charged on a cap that no premise bounds from above and that is at least min(n, 256) M for n machines. At this least cap, 128 machines and
2^59 steps it is about 2^-136 at T = 128 and 2^-256 at T = 3. The term 2^-133 for each key sums to 2^-110 over 2^23 keys. The terms for collisions pass 1 from about 2^256 calls on.

*What voids.* Budget and caps are read at the end, over all keys, and a budget that has failed stays failed. Five steps at each member of any one committee void the claims on all keys, with no fall, no approval and an exact repeat of
an honest reply, in a key generation that never ends (15 steps at N = 3, `Keys/WitnessVoids`). By reading, four suffice: a start, a copy and two replies to round 1. So do f + 1 falls in a committee that holds no key (2 at T = 3).
The proof in proofs/resets-moulin-majority.md gives up the keys of this session or committee alone. About 2^24 steps that need no approval pass the cap of 2^23
key generations, and void the claims too. This cap cannot be lifted, since 2^59 steps make 2^58 identifiers,
and 2^58 times the term 2^-56.8 for one key, at the work below, passes 1. A committee must stay under its bound also after its key has moved on, and Corollary H of that file is left out.

*What excuses.* A message is excused once one signing set has the approval of one request from each of its members that never fell, so T - f approvals and f falls, also later ones, excuse it. The request names the set and the attempts. It
may name any stored sharing with the same identifier of key generation, also under another public key. Resharings start with no approval and move a key to any other committee of the setup, so T and f are those of the weakest committee. Two
approvals and one fall in a committee of 3 excuse a message under a key that 128 machines made (`Keys/WitnessHands` runs the move, and `Keys/WitnessVoids` has
committees of 125 and 3). The game of proofs/resets-moulin-majority.md counts only the committees toward which a
standing old party approved a move. Old parties start on sharings that they stored, and a new party on any named key. Each machine sits in one fixed committee and has one honest key for life, so no key is chosen or copied by the adversary.
Seeds and hedges are uniform and drawn directly. The specification derives them from fresh bytes (first bytes in proofs/resets-moulin-majority.md, where a fall
shows them). For this the bounds need the erasure of these bytes or one more hop, and neither has a
term. The spare keys are an artefact of the model: a process reads them toward machines outside its run, and no message of the specification does.

*Work* is not counted, nor are private calls here, and it voids the bounds long before the terms of the layer do. The reduction draws streams that give a shown dither or shown wide integers, and no sampler is joined for these draws. No
counted form of the game with late names exists. `Keys/Algorithm/Statement` counts all calls of the solvers against ML-DSA, and prices work and memory. At 128 machines and 2^59 steps, with indexed tables, a solver takes about 2^124 steps
and 2^103 bytes, at the example prices of `Adaptive/Counted`, which counts for another game and another class of adversaries and is not joined. Read at the core-SVP estimate of 181.0 bits for ML-DSA-65, this leaves 2^-33.8 in sum over 2^23
keys, or 2^-30 at the 2^128 steps of the formula of that file. These sums leave out the answers to calls, which lead from about 2^105 calls of H on. With the answers to 2^128 calls the sum is 2^-11.8 at one permutation for a call, 2^-10.7
for H on 600 bits and 2^-3.6 for ExpandA, at the prices of `Adaptive/Counted/Numbers`. The answers to about 2^118 calls on streams void it. As written the reduction takes about 2^185 steps of its own at r = 1, and over 2^191 from r = 2^51
on, which voids one key. So do its answers to 2^50 calls of the PRF after 2^59 starts.

*More machines.* All figures above are for one committee of 128, where no resharing fits. Two committees of 128 with all 2^16 pairs give 2^-109.7, 2^-89 and 2^-53 for the KEM by the search (2^-90, 2^-67 and 2^-31 priced on streams),
2^-90.6, 2^-67.6 and 2^-31.6 at 252.6 bits (2^-68.6, 2^-45.6 and 2^-9.6), and 2^-135 for the check. The specification gives a committee one key, so 2^23 keys at 128 parties take 2^30 machines. There r = 1 inside the committees gives 2^-88.7
at 2^37 pairs, or 2^-69 priced on streams (2^-69.6 and 2^-47.6 at 252.6 bits). The pace that each adversary meets has 2^119 places. It gives 2^-9 for the search, which is void once it is priced or read at 252.6 bits, 2^-55.8 for failures
and 2^-18 for repeats, though at most 2^8 M = 2^67 ciphertexts are made. The sum for ML-DSA at 181.0 bits is then 2^-28.8 or more over the light simulator, and 2^-12.8 or more over the full one, which the bounds name. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Common Common.Threshold Finset Moulin.Proof
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The moves and falls of the reduction in the game. -/
def moves (M : ℕ) : ℕ := 2 ^ 13 * M + 2
/-- The calls of oracles by honest code and by the reduction, for M steps and falls. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 14 * G.n + 2 ^ 23) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11) * (M + 1)
/-- The root terms: eight searches for a secret of 64 bytes, new streams under seals, and a search for a sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  8 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions and guessed tags of 32 bytes. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  8 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    8 * secrets G M ^ 2 / 2 ^ 513 + 2 * v.collide 1 c (1 / 2 ^ 512) + M * G.n / 2 ^ 256
/-- The caps leave room for M steps. Those on keys and resharings stand in the goal. -/
def Room (G : Setup) (M : ℕ) : Prop := G.Fit ∧ min G.n 256 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
/-- The premises for n calls and M steps and falls. Ciphertexts have 1,568 bytes. -/
def Fits (W : Gear G) (n M : ℕ) : Prop :=
  Room G M ∧ Sized G (moves M) ∧ n + own G M ≤ 2 ^ 258 ∧ ∀ y m, (W.K.enc y m).1.length = 1568
variable {W : Gear G}
/-- The starts of key generations and resharings at machine i. -/
def keyStart (i : Party G) : Threshold.Move (layered W) → Bool
  | .step j _ (.inr (.start _ t _)) => decide (j = i) && !(t matches .batch ..)
  | _ => false
/-- The starts that make a key for an ordered pair outside P. -/
def outside (P : Finset (Party G × Party G)) : Threshold.Move (layered W) → Bool
  | .step i _ (.inr (.start _ t _)) => ∃ j ∈ mates i t, (i, j) ∉ P | _ => false
/-- At most M steps, falls and reads of the directory. Each machine starts at most r key runs, with partners in P. -/
def Paced (A : Threshold.Adversary (layered W) α) (M : ℕ) (P : Finset (Party G × Party G)) (r : ℕ) : Prop :=
  Sends Threshold.Move.isOracle A M ∧ ∀ y, (∀ i, Law.Calls (keyStart i) (A y) r) ∧ Law.Calls (outside P) (A y) 0
/-- The terms of the KEM at c calls: failed and repeated ciphertexts, and for each ordered pair of machines an advantage in IND-CCA2 with one key and
r challenges, and a guess of 32 bytes. -/
def kemTerm (fin : α → Seats W → X Bool) (P : Finset (Party G × Party G)) (r : ℕ) (A : Threshold.Adversary (layered W) α) (c : ℕ) : ℝ := let k := kit W P r
  OnBytes.placeTerms k + ∑ p ∈ P, (ManyKeys.cca W.K Unit r ((OnBytes.toKem k p).run ((upper W fin).run A)) + 4 * c / 2 ^ 256)

/-- A forgery, against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (W : Gear G) n M P r A, Fits W n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M P r →
  let c := n + own G M
  chance W forged A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer W (forging G)).run A)) + fixedPoint c (moves M)) +
    collision c (moves M) + addedTerm (.counted n) G (own G M) M + kemTerm judged P r A c
/-- The forger for key number κ around an adversary B in the game, which signs with a found key, and the chance that signing fails. -/
def resigned (G : Setup) (B : Attacker G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerFallsLate G κ B pre) + 1 / 2 ^ 171
/-- A key, or the share of a party that never fell. -/
def Secret : Prop := ∀ (G : Setup) (W : Gear G) n M P r pre A, Fits W n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M P r →
  let c := n + own G M
  chance W exposed A ≤ lossFalls G (fun κ => resigned G ((unlayer W (naming G)).run A) pre κ + fixedPoint c (moves M)) + addedTerm (.counted n) G (own G M) M + kemTerm sighted P r A c
/-- The reduction makes one call for each call of the adversary beside its own, and a bounded number of other acts. It answers a call of an oracle by
at most one call, of the game or of a private oracle, with no draw and no change of state. -/
def Counted : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (pick : Pick G α), let L := unlayer W pick
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Act.isOra fun _ => true) 1 L.host ∧ L.Profile Threshold.Move.isOracle Act.isOra (max · 1) ∧
  ∀ M A, G.Fit → Sends Threshold.Move.isOracle A M → L.Own Threshold.Move.isOracle (onBelow Act.isOra) A (own G M) ∧ Sends Act.isOra (L.run A) (moves M) ∧
    ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Act.isOra (L.run A i) (n + own G M)
/-- The solver makes a bounded number of calls of Encaps and Decaps, whatever the adversary asks of the oracles. -/
def SolverCounted : Prop := ∀ (G : Setup) (α : Type) (W : Gear G) (fin : α → Seats W → X Bool) P r M A p y, G.Fit → Sends Threshold.Move.isOracle A M →
  Law.Calls (fun _ => true) ((OnBytes.toKem (kit W P r) p).run ((upper W fin).run A) y) (2 ^ 8 * M)
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (W : Gear G) x g, (model W).answer (.oracle x) g = .ask x fun y => .ret (y, g)
/-- At most f members of each committee have fallen, and in each session at most e parties that never fell and fork are among the signers of a batch, the parties of a key
generation, or the old parties of a resharing. -/
def Forked (w : Log (layered W)) (e : ℕ → ℕ) : Prop := G.Bears {j | w.Corrupt j} ∧ ∀ t rid, Ran w t rid →
  #{j ∈ t.signers | ¬ w.Corrupt j ∧ ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- With at most f falls and e such parties in each session, where f + e is below the threshold, the budget holds on each path. -/
def Borne : Prop := ∀ (G : Setup) (W : Gear G) (α : Type) (e : ℕ → ℕ) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α), G.Fit →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → ∀ y ∈ (fixed o ((model W).play ∅ A)).support, Forked y.2.log e → Budget y.2.log
end MoulinMajority.Adaptive.Sealed.Keys
