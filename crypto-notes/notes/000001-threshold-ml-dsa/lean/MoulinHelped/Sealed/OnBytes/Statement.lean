import MoulinHelped.Sealed.OnBytes.Relay
import MoulinHelped.Sealed.OnBytes.SecretClaims
/-! # The sealed game of helped Moulin on bytes: the claims

The game and its limits are in `OnBytes/Game`. The forger runs the relay of `OnBytes/Relay` under the reduction of `OnBytes/Reduction`. The premises, the counts and
the terms are those of `OnBytes/Claims` and `OnBytes/SecretClaims`, whose limits hold here too: at most f static corruptions in each committee with f < T and 2 f < N ≤ 128,
at most 2^23 keys, 2^59 steps and 2^258 calls, an honest signer on one line in each session of all keys, and key-only forgery of stock ML-DSA-65 with t shown. The relay adds at
most four calls for each step, one private call for each call, and 2^-2000 for streams and pads whose words are spent. The encapsulation keys of the committee must differ.

*Terms.* The key-only term is not computed. It is to be read for each key at the work of the forger, which holds that of the relay, and at 2^23 keys it leads.
By the linear rule for lattice attacks in security/margins.md, a heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for one key and
2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with the 2^151.3 blocks of the relay. Over 2^23 keys it is void from about 2^162 calls, or
2^139 with the relay. In the model Core these four figures over 2^23 keys are 2^-30, 2^-6.5, 2^157 and 2^134. In the model Depth 2^40, whose depth counts gates
and not layers of calls, it is about 2^-20 for 2^23 keys (2^-18 at four calls for each call), and void from about 2^147 calls, or 2^124 with the relay. The
figures with the relay take indexed tables and one pass over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a
stream of a pair or on a pad, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at
the core-SVP estimates, or 2^133 and 2^115 for one key). The reduction wraps the processes of a machine at each step (`giving`, `Books.mended`), so its work is cubic in
the steps, over 2^176 at 2^59 steps. This voids the sum from about 2^53 steps and the term of one key from about 2^60 at the core-SVP estimate of 181.0 bits, or from 2^47
and 2^55 at 164.3 bits with a quantum sieve (code/calc/security/resets-moulin-majority-work.py). The counts of steps take no call. At 2^128 calls the scans of its lists
alone void the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles
free. Read as written, the tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. Among the other
terms those for runs and keys
lead: at least 2^-103 at 2^59 steps and 128 machines, and 2^-110 at 2^23 keys. Guessed verdicts cost 2^-123 at 2^59 steps beside a short
set-up. No term is for ML-KEM.

*Work.* Calls are counted, and work is not. As written, each call of XOF or PRF draws a private string of 2^25 bytes, or reads all eight streams of a dither
(2^28 bytes) in its place if it asks for one of them, a call under a run key reads all streams of a pair, and a call
for a pad reads 2^21 pairs of values. By hand, 2^128 calls cost the forger up to 2^151.3 blocks of 256 bytes beside the 2^98 steps for dithers. The choice of the point
that an input names, the cut of tasks and requests into parts and the draw of streams for a given dither have no code. The set-up and the maps `level` and `name` are free code
inside the forger.

*Quantum figures.* Each call counts twice, so a term for collisions is 2^-122 at 2^128 classical calls. The bound on forgery is empty from about 2^168.3 classical calls, or 2^167.7
calls in superposition in full depth, and the bounds on secrets from 2^168.7 or 2^168.1. These figures leave out the cut of H, whose term `OnBytes/Game` prints,
and the key-only term. By hand, a search among challenges, at four calls in four layers for each call, voids the key-only term over 2^23 keys once calls times
layers reach about 2^196, so from about 2^98 calls in full depth. No claim shows the step that signs with a found key to be a quantum algorithm, so the
bound on secrets is also stated from key recovery by the finder alone. `OnBytes/Algorithm` names the circuits. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common Common.Threshold Finset MoulinMajority
open MoulinHelped.Sessions (types Room)
variable {G : Setup} {V : Type} (N : Setting G V)

/-- No two parties of the committee have one encapsulation key. -/
def Setting.Apart : Prop := ∀ i ∈ G.members N.home, ∀ j ∈ G.members N.home, N.key i = N.key j → i = j
/-- The chance of a right secret, within the budget. -/
def exposureOnBytes (A : Threshold.Adversary (onBytes N) Guess) : ℝ := reach N found A

/-- Against a classical adversary with n calls. -/
def BytesUnforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n M (level : Fin 5) A, Fits N.form n₀ M₀ S₀ (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  forgeryOnBytes N level A ≤ loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run A))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def BytesUnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply (Forgery (types G V))), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (forgeryOnBytes N level A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run A.shadow))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- Keys and shares, against a classical adversary. -/
def BytesSecret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n M pre A, Fits N.form n₀ M₀ S₀ (n + 4 * M) M → N.Apart →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + 4 * M + n₀ + own G M
  exposureOnBytes N A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run A)) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000
/-- Keys and shares, against calls in superposition. -/
def BytesSecretQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N A.shadow) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run A.shadow)) pre κ +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The quantum claim on forgery for each program with the gains of such an adversary. -/
def BytesUnforgeableBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M (level : Fin 5)
  (B : Threshold.Adversary (onBytes N) (Forgery (types G V))), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (forgeryOnBytes N level B) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run B))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The same on keys and shares. -/
def BytesSecretBy : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M pre
  (B : Threshold.Adversary (onBytes N) Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N B) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run B)) pre κ +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The quantum claim on keys and shares from key recovery by the finder alone, for each program with these gains. -/
def BytesSecretByFinder : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M
  (B : Threshold.Adversary (onBytes N) Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  (Gains.quantum n d h).Bounds Threshold.Move.isOracle B → Sends Threshold.Move.isOracle B M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N B) (loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ ((exposing N.form).run ((relay N _).run B)))) +
    v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The same against calls in superposition. -/
def BytesSecretQuantumByFinder : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n d h M
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply Guess), Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → N.Apart →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (exposureOnBytes N A.shadow) (loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerProbed G true κ
    ((exposing N.form).run ((relay N _).run A.shadow)))) + v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state. It makes at most four calls below
for each step beside the step itself. -/
def Relays : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay N α).host ∧
  (relay N α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M A, Sends Threshold.Move.isOracle A M → (relay N α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M) ∧
    Sends Threshold.Move.isOracle ((relay N α).run A) M ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay N α).run A i) (n + 4 * M))
/-- A forgery or a secret that is found on bytes is found by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V), G.Ok → N.Apart →
  (∀ level A, forgeryOnBytes N level A ≤ forgery N.form level ((relay N _).run A) + 1 / 2 ^ 2000) ∧
  ∀ A, exposureOnBytes N A ≤ exposure N.form ((relay N _).run A) + 1 / 2 ^ 2000
end MoulinHelped.Sealed.OnBytes
