import MoulinMajority.Sealed.Adaptive.OnBytes.Relay
import MoulinMajority.Sealed.Adaptive.OnBytes.Claims
/-! # The sealed game on bytes, with falls: the claims

The game and its limits are in `Game`, among them the premise that the keys which a fall shows are independent of all key runs. The forger runs the relay of `Relay` under the reduction of `Reduction`. The premises, the counts and the terms are
those of `Claims`, which are those of `Sealed/Adaptive/Statement`, whose limits hold here too. A forgery, a key or a share costs one key-only forgery of stock ML-DSA-65 with t shown for each key: an advantage ε counts as 1.07 ε^(511/512) + 2^-133, and the sum runs over the cap on keys.
The relay adds at most four calls for each step, one private call for each call, and 2^-2000 for streams whose words are spent. The encapsulation keys of the committee must differ. No set of parties and no good party is guessed.
Short paths name files of this folder. All figures below are by hand, at 128 machines, unless a claim is named.

*Counts.* M counts approvals, starts, copies, inputs and falls. The caps allow 2^59 steps. A phase takes seven steps at each signer, so these buy at most 2^49.2 phases at 128 signers, short of 2^64 signatures, the count in NIST's call for signature schemes.

*Programmed oracles.* All oracles are random, and the reduction programs some of them, at a fall also after their use: the streams under run keys, behind dithers and under seals, and the hashes of tags. The relay answers a call of XOF
for a stream under a run key from a private string of its own, into whose words it sets the field elements.

*Keys and shares.* A key or a share costs one key-only forgery for each key, by a forger that signs a random message with the found key and fails with chance at most 2^-171. These bounds have no term for two messages with one μ. A share counts only whole: modulo q, or its 2,816 values for the key modulo P. No claim names the outputs of batches, such as nonces and masks, or the pair keys and hedges of standing machines.

*Terms.* The added term is no margin of the scheme on bytes. The terms for ML-KEM are absent, and under falls they lead those of the layer: Table 4 of
proofs/resets-moulin-majority.md estimates them at 2^-77.7 to 2^-57.8 for 25 parties and a quantum search with 2^128 calls in depth 2^32 (the quantum core-SVP
estimate of 229.2 bits for ML-KEM-1024 leads this search by 13.8 bits for each ciphertext, `Sealed/Adaptive/Keys/Quantum/Statement`), and
`Sealed/Adaptive/Keys/Statement` at 2^-92.6 to 2^-33.6 for 128 parties and 2^128 classical calls, read at the core-SVP estimate of 252.6 bits for ML-KEM-1024,
by the number of starts of key runs (2^-70.6 to 2^-11.6 once calls on streams are priced). `Met` in `Witness` bounds the added terms by 2^-184 and 2^-190. The
2^-133 for each key sums to 2^-110 over 2^23 keys, and the error of the check on shared products is about 2^-136 at T = 128, 2^59 steps and the least cap on
runs (2^-256 at T = 3 in a committee of 128), where no premise bounds this cap above.
In the quantum bounds each call counts twice in the cap, and the terms for collisions count a call in superposition and a layer three times. With as many classical calls as calls in superposition, each such term is 2^-119.4 at 2^128 calls and 2^-23.4 at 2^160
in depth 2^32, and 2^-118.0 and 2^-22.0 in full depth. The terms for collisions alone pass 1 from about 2^256 classical calls on, and in the quantum bounds from about 2^168.

*Work.* Calls are counted. The work and the memory of the relay, of the reductions and of the solver over ideal channels are not, and the counted forms of `Adaptive/Counted` do not cover this relay. `Algorithm/Statement` prices them,
at 2^59 steps and beside the acts of the set-up. The choice of the point that an input names, the cut of tasks and requests into parts, tests of equality on infinite lists of values and the draw of streams for a given
dither have no code. The set-up and the maps `level` and `name` are free code inside the forger. The solvers keep private random oracles, which no lemma trades for a standard assumption, and no bound has a term for a keyed function in their place.

*Where the bounds say nothing.* Work is read against the core-SVP estimates for ML-DSA-65, which are 181.0 bits, and 164.3 bits with a quantum sieve. A sum is void once it reaches 1.
- The theorems hold the solvers as written. Each figure here is one strategy, and mixed strategies void the bounds earlier. The reduction alone takes 2^177.1 steps at 2^59 steps of the adversary. This voids the sum over 2^23 keys from about 2^52.6 steps
  at 181.0 bits and from 2^47 at 164.3, and one key from 2^54.7 steps at 164.3. With no step at all, the relay voids the sum from 2^110 classical calls that
  read a whole stream at 181.0 bits, and from 2^92.3 in superposition at 164.3. It voids one key from 2^133 and 2^115.3 such calls
  (code/calc/security/resets-moulin-majority-work.py). After 2^59 steps with 63 falls, the scans
  void one key at 181.0 bits from 2^109.3 calls on streams. These figures take private oracles as free. Read as written, their tables
  void the sum from about 2^79 classical calls and one key from about 2^91, with no step. The simulator has no figure, so no range is given in which these solvers leave a margin.
- With indexed tables, a form that is not written, the own work is about 2^122.3 steps at example prices. This leaves 2^-35.5 in the sum at 181.0 bits and, if these steps are classical, 2^-18.8 at 164.3 (Table 1 of
  `Sealed/Adaptive/Algorithm/Statement`). At 181.0 bits the answers to 2^128 classical calls of H leave about 2^-12 at one permutation for a call. At the prices in Table 3 of `Adaptive/Counted/Numbers` they leave 2^-10.7 for inputs of 600 bits and 2^-8.0 for μ and w₁,
  and calls of ExpandA leave 2^-3.6. Calls of XOF for the streams of a pair void the sum from 2^117.6 classical calls at 181.0 bits. At 164.3 they void it from
  2^99.9 calls in superposition, and from about 2^36 without quantum-accessible memory. So do 2^99 calls of H in full depth, with the constant of the search
  left out (2^98 at the price of security/margins.md).
- The specified committee keeps one key. At a cap of one key the indexed form is void from about 2^140 classical calls on streams at 181.0 bits. At 164.3 it is void from 2^122 such calls in superposition, from about 2^59 without quantum-accessible memory,
  and from 2^110.7 calls of H in full depth (2^109.6 at that price). -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Common Common.Threshold Finset
open MoulinMajority.Adaptive.Sessions (types Room)
variable {G : Setup} {V : Type} (N : Setting G V)

/-- No two parties of the committee have one encapsulation key. -/
def Setting.Apart : Prop := ∀ i ∈ G.members N.home, ∀ j ∈ G.members N.home, N.key i = N.key j → i = j
/-- The chance of a right secret, within the budget. -/
def exposureOnBytes (A : Threshold.Adversary (onBytes N) Guess) : ℝ := reachIf N Budget found A

/-- Against a classical adversary with n calls. -/
def BytesUnforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n M A, Fits N.form n₀ M₀ S₀ (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  forgeryOnBytes N A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer N.form).run ((relay N _).run A))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def BytesUnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply (Forgery (types G V))), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (forgeryOnBytes N A.shadow) (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer N.form).run ((relay N _).run A.shadow))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- Keys and shares, against a classical adversary. -/
def BytesSecret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n M pre A, Fits N.form n₀ M₀ S₀ (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  exposureOnBytes N A ≤ lossFalls G (fun κ => resigned G ((exposing N.form).run ((relay N _).run A)) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Keys and shares, against calls in superposition. -/
def BytesSecretQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N A.shadow) (lossFalls G fun κ => resigned G ((exposing N.form).run ((relay N _).run A.shadow)) pre κ +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- The quantum claim on forgery for each program with the gains of such an adversary. -/
def BytesUnforgeableBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M
  (B : Threshold.Adversary (onBytes N) (Forgery (types G V))), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (forgeryOnBytes N B) (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer N.form).run ((relay N _).run B))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- The same on keys and shares. -/
def BytesSecretBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M pre
  (B : Threshold.Adversary (onBytes N) Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N B) (lossFalls G fun κ => resigned G ((exposing N.form).run ((relay N _).run B)) pre κ +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state. It makes at most four calls below
for each step beside the step itself. -/
def Relays : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay N α).host ∧
  (relay N α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M A, Sends Threshold.Move.isOracle A M → (relay N α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M) ∧
    Sends Threshold.Move.isOracle ((relay N α).run A) M ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay N α).run A i) (n + 4 * M))
/-- A forgery or a secret that is found on bytes is found by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Fit → N.Apart →
  (∀ A, forgeryOnBytes N A ≤ forgery N.form ((relay N _).run A) + 1 / 2 ^ 2000) ∧
  ∀ A, exposureOnBytes N A ≤ exposure N.form ((relay N _).run A) + 1 / 2 ^ 2000
/-- A forgery at any level of the common game, counted at approval and under a share whose holder stands, is a forgery here. -/
def BytesLevels : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (level : Fin 5) A,
  reachIf N Budget (fun f g => do pure ((← (model N.form).unapproved level f g) ∧ Stands g f.origin.com.label)) A ≤ forgeryOnBytes N A
/-- With at most f falls in each committee and at most e forked signers in each session, where f + e is below the threshold, a forgery or a right secret lies within the budget. -/
def BytesBorne : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (e : ℕ → ℕ), G.Fit → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, reachIf N (Forked · e) forges A ≤ forgeryOnBytes N A) ∧ ∀ A, reachIf N (Forked · e) found A ≤ exposureOnBytes N A
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def BytesOraclesPassed : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) x g, (modelOnBytes N).answer (.oracle x) g = .ask x fun y => .ret (y, g)
end MoulinMajority.Adaptive.Sealed.OnBytes
