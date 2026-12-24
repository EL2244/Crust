import MoulinHelped.Sealed.OnBytes.Reduction
import MoulinHelped.Probed.Light
/-! # The sealed process of helped Moulin on bytes: the claims for any formats

These are the claims of `Sealed/Statement` for the process that reads bytes, with its own kinds of points. `OnBytes/Statement` carries them to Hash, XOF and PRF.
The scheme and its budget are in `OnBytes/Process`, and the reduction in `OnBytes/Reduction`. The adversary supplies each draw, copies
processes and starts new ones. While each session has an honest signer whose steps lie on one line, a forgery costs a key-only forgery of
stock ML-DSA-65 with t shown, as in `MoulinHelped/Statement`, and terms for guessed keys, tags, seals and verdicts and for collisions. The forger runs over
the game of `Probed/Model/Game`. The claims here are on forgery, counted at approval. `OnBytes/SecretClaims` has those on keys and shares.
A committee of N parties bears f corrupt parties, where 1 ≤ f < T and 2 f < N ≤ 128, with the small parameter set (`Setup.Ok`). At
f = T - 1, which needs 2 (T - 1) < N, all signers but one may be corrupt.

*Ideal or left out.* Keys come from a classical set-up over ideal channels, which starts no batch and ends before the adversary starts. Corruption is static.
Pair keys and hedges are uniform, and all hashes are random oracles. The claims hold for any formats with sealed messages of public length up to 2^25 - 48 bytes, so they hold for
any public values in contexts and for any rule by which a six-round phase may end with no fault. A failed step of a phase drops the batch. Nothing else is erased, and there
is no clock. The budget ranges over all sessions of all kept keys. So one session in which all honest signers fork voids the claims for each key of the game,
where proofs/resets-moulin-majority.md counts key by key. A run that hands a process an input that is read already wins nothing (`Fed`).

*Counts.* M counts all steps of the adversary, over all parties and keys: approvals, starts, copies and inputs. Each step is charged one
batch, 32 attempts and one run for each machine, up to 128. So the caps allow at most 2^59 steps, where that file allows 2^79
messages. By hand, with batches of 32 and one attempt for each phase, these steps give about 2^54 signatures in all at 2 of 3 and 2^50
at 34 of 100.

*Terms.* A run costs 2^-169 in `loss`, at least 2^-103 in all at 2^59 steps and 128 machines, beside 2^-110 for 2^23 keys. This term passes the
2^-133 of a key from about 2^36 runs for each key on, and no premise bounds the cap on runs from above. Guessed verdicts cost
(M₀ + 2 M) / 2^183. This is 2^-123 at 2^59 steps, and it leads after a long set-up: 2^-94 at 2^89 moves. The other added terms grow with the number of all machines. They
are no margin of the layer: the terms for ML-KEM and its secrets of 32 bytes, which lead among them in proofs/resets-moulin-majority.md, are absent here.
The classical bound is empty from about 2^256 calls on. The quantum terms for collisions are cubic, so they are weaker than in that file: each is at least 2^-125 at 2^128
classical calls, and the quantum bound is empty from about 2^169 calls on, if these are classical or in full depth. The terms of the keys pass 1 sooner, and the reduction as written voids their sum over 2^23 keys within the 2^59 steps (`OnBytes/Statement`).

*Work.* Calls of H and moves of the reduction are counted. Calls of its private oracles and its work are not, and one private answer is
up to 670 MB. The set-up, the formats and the map `level` run inside the forger. For each new identifier the simulator draws 38 streams of
2^21 pairs of values for each ordered pair of machines, and a copy with one reply opens an identifier. By hand this is over 2^98 pairs
at 128 machines and 2^59 steps, and it grows with the square of the number of machines, which no cap bounds. The light simulator draws
for the pairs of a session, and at an abort for each machine outside it (`Light`). Over each simulator a first step reads the streams
of two pairs for each corrupt machine of the game. By hand this is over 2^114 pairs of values at 2^23 committees of 128 parties with 63
corrupt ones each. The reduction also draws streams that give a shown dither, about 2^98 steps of work at 2^59 steps by hand, with no sampler joined (`Sealed/Algorithm`).

*Quantum form.* `Pointwise` says that the reduction answers a call of an oracle by at most one call, from lists that it keeps. To run it
around a quantum adversary needs quantum-accessible memory for these lists and a quantum-secure function for its private oracles.
`OnBytes/Algorithm` reads the forger around it, under the relay from bytes, as a quantum algorithm, where calls are counted and work is not. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common Common.Threshold Finset
open MoulinMajority
open MoulinHelped.Sessions (types Room)
variable {G : Setup} {V : Type} (D : Form G V)

/-- The moves of the reduction in the game. -/
def moves (M₀ M : ℕ) : ℕ := M₀ + 2 ^ 11 * M + 2
/-- A bound on the classical calls of honest code, and on the calls of the game's oracles by the reduction beside the adversary's, for M steps. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 8 * G.n + 2 ^ 17) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level: pair keys and hedges, draws, secrets, run keys and seeds. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 64 * G.n + 64) * (M + 1)
/-- The root terms at c classical calls of honest code, the set-up and the reduction: searches for a secret of 64 bytes at five levels,
charged six times, new streams under seals, and a search for a sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  6 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions of hashes and nonces, guessed tags of 32 bytes, and guessed verdicts,
before their context is closed and after. -/
def addedTerm (v : Gains) (G : Setup) (c M₀ M : ℕ) : ℝ :=
  6 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    6 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 c (1 / 2 ^ 512) + M * G.n / 2 ^ 256 + M / 2 ^ 183 + (M₀ + M : ℕ) / 2 ^ 183
/-- The premises: the set-up makes n₀ calls and M₀ other moves, S₀ of them starts, and the adversary n calls and M steps. -/
def Fits (n₀ M₀ S₀ n M : ℕ) : Prop := G.Ok ∧ Room D.driver n₀ M₀ S₀ M ∧ Clean.Sizes G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258

/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  forgery D level A ≤ loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer D).run A)) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted n) G (n₀ + own G M) M₀ M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (forgery D level A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer D).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M)
/-- The same for any program with the gains of such an adversary behind a relay that adds one private call to each call and makes m
calls of its own. -/
def UnforgeableUnder : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h m M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ (2 * (n + d + h) + m) M → ((Gains.quantum n d h).under (· + 1) m).Bounds Threshold.Move.isOracle A →
  Sends Threshold.Move.isOracle A M → let N := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) m; let c := n₀ + own G M
  Near (forgery D level A) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer D).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M)
/-- The reduction makes one call for each call of the adversary beside its own, and a bounded number of other moves. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (A : Threshold.Adversary (layered D) (Forgery (types G V))), G.Ok →
  Room D.driver n₀ M₀ S₀ M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((unlayer D).run A i) (n + n₀ + own G M)) ∧ Sends Move.isOra ((unlayer D).run A) (moves M₀ M)
/-- In each session under which an honest party stepped, the corrupt signers and the honest signers whose steps fork are together fewer than
the threshold of the committee. Beside c corrupt signers, T - 1 - c honest signers may fork, and any number of helpers. A batch has T
signers, so this is the budget in the form of a count. -/
def FewForks (w : Log (layered D)) : Prop := ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
  #(t.signers ∩ G.corrupt) + #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} < G.threshold t.committee
/-- In a log where honest parties step only on batches that pass their tests, the two conditions are one. -/
def FewHits : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : Log (layered D)), G.Ok → (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) →
  (∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → t.Ok ∧ t matches .batch ..) → (FewForks D w ↔ Budget w)
/-- So a forgery with few forks has the chance of a forgery within the budget. -/
def Borne : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (level : Fin 5) A, G.Ok →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun f g => do pure ((← (model D).unapproved level f g) ∧ FewForks D g.log ∧ Fed g.log)) A = forgery D level A
/-- The count of Corollary D of proofs/resets-moulin-majority.md, which does not read who is corrupt, taken session by session: at most e honest signers fork in
each session, where f + e is below the
threshold of the committee. It gives few forks. At f = T - 1 it leaves e = 0. -/
def ByCommittee : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : Log (layered D)) (e : ℕ → ℕ), G.Ok →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → (∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
    t.Ok ∧ #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee) → FewForks D w
/-- In each session under which an honest party stepped, at most e honest signers have steps that fork. -/
def Forked (w : Log (layered D)) (e : ℕ → ℕ) : Prop := ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
  #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- The reduction answers a call of an oracle by at most one call, of the game or of a private oracle, with no draw and no change of
state. In its other steps it makes a bounded number of calls of the game's oracles. -/
def Pointwise : Prop := ∀ (G : Setup) (V : Type) (D : Form G V),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (unlayer D).host ∧
  (unlayer D).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ n₀ M₀ S₀ M A, G.Ok → Room D.driver n₀ M₀ S₀ M → Sends Threshold.Move.isOracle A M →
    (unlayer D).Own Threshold.Move.isOracle (onBelow Move.isOra) A (n₀ + own G M)
/-- The forger over the light simulator has the same advantage, so both bounds hold with it. -/
def Light : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) κ A, G.Ok →
  World.rom.nma65 true ((Probed.lightForging G false κ).run ((unlayer D).run A)) = World.rom.nma65 true (forgerProbed G κ ((unlayer D).run A))
end MoulinHelped.Sealed.OnBytes
