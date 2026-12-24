import MoulinMajority.Sealed.Keys.Statement
import MoulinMajority.LateNames.Statement
/-! # Key generation, resharing, batches and online phases under the sealed layer: unforgeability

The scheme, its budget and its goal are in `Keys/Layer`, the reduction in `Keys/Reduction`, and the terms in `Keys/Statement`. The adversary
supplies each draw, copies processes, and starts each run on any sharing that a party ever stored. While each session has a good party and
the caps hold, a forgery costs a key-only forgery of stock ML-DSA-65, as in `LateNames/Statement`, and terms for guessed keys, coins, tags and
seals and for collisions. `Keys/Secret` has the claims on keys and shares. All secrecy of a key run rests on a uniform secret hedge and an honest KEM key at each machine, from a sound source. The goal reads the identifier of the key generation alone, so an approval under one stored key excuses a forgery under another with that identifier, and `Keys/OwnKey` has the form that compares the public keys. The bound is a sum over the allowed keys.

*Counts.* M counts all steps of the adversary: approvals, starts, copies, inputs and calls of the KEM. Each step is charged one batch and
32 attempts, so the caps allow at most 2^59 steps, where proofs/resets-moulin-majority.md allows 2^79 messages. The premises allow at most 2^23
identifiers of key generation, and the bound holds a term of 2^-133 for each, so 2^-110 at the cap. The cap stands in the goal, and key runs need no
approval. So about 2^24 steps at one honest machine end the claims for all keys, with no party hit. That file counts key by key.
Calls of H and moves of the reduction are counted. Calls of its private oracles and its work are not, and a reply to round 1 reads two
answers of about 670 MB for each corrupt machine and each changed ciphertext. The forger over the light simulator has the same advantage
(`LateNames/Light`).

*Terms.* An encapsulation is a counted classical step, so no offline search for coins occurs. The terms for ML-KEM and the cap of 2^39 ciphertexts in all, which
proofs/resets-moulin-majority.md has, are absent, and the added term is no margin of the layer on bytes. The root term is led by the
secret of 32 bytes: it is about 2^-47 at 2^128 calls in 2^32 layers, and the quantum claims are empty once calls times layers reach 2^254. At the generic price
of a search, 4DQ/2^225 at two calls in two layers for each call, the key-only term over 2^23 keys is about 2^-38 at these counts and 1 from about 2^198 (by
hand). By the linear rule for lattice attacks in security/margins.md, a heuristic that counts gates, this term leads: about 2^-35 at 2^128 classical calls and
2^-20 in depth 2^40 gates (2^-19 at two calls for each call), void from about 2^162 and 2^147 calls, or 2^140 and 2^125 at the work that `Keys/Algorithm` gives for indexed tables. As written the reduction voids this sum within the 2^59 steps.
The
terms for collisions are cubic in the classical calls, so the quantum claim on forgery is also empty from about 2^169 classical calls on, or once classical
calls times the square of quantum calls reach about 2^508, and the claim on the reduction at 2^170 and 2^509.

*Quantum form.* `Pointwise` says that the reduction answers a call of an oracle by at most one call, from lists that it keeps. To run it
around a quantum adversary needs quantum-accessible memory for these lists.
`Keys/Algorithm` names the circuit whose advantage is the term of the bound, where calls are counted and work is not. It keeps private
oracles that no lemma trades for a standard assumption, so it is not a forger beside H alone. At 2^128 calls in 2^32 layers each chance up
to 2^-94 meets the bound (`Floors` in `Keys/Secret`). -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Common Common.Threshold Finset

/-- The premises for n calls and M steps. -/
def Fits (G : Setup) (n M : ℕ) : Prop := Room G M ∧ Clean.Sizes G (moves M) ∧ n + own G M ≤ 2 ^ 258
/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (W : Wire G) n M A, Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let c := n + own G M
  forgery W A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
    addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Claim),
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (forgery W A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The reduction answers a call of an oracle by at most one call, of the game or of a private oracle, with no draw and no change of
state. In its other steps it makes a bounded number of calls of the game's oracles. -/
def Pointwise : Prop := ∀ (G : Setup) (W : Wire G), Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (unlayer W).host ∧
  (unlayer W).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ M A, G.Ok → Sends Threshold.Move.isOracle A M → (unlayer W).Own Threshold.Move.isOracle (onBelow Move.isOra) A (own G M)
/-- In each session at most e honest parties that fork are among the signers of a batch, the parties of a key generation, or the old parties
of a resharing. -/
def Forked {G : Setup} {W : Wire G} (w : Log (layered W)) (e : ℕ → ℕ) : Prop := ∀ t rid, Ran w t rid →
  #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- In the game, a forgery with at most e such parties in each session, where f + e is below the threshold, lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (W : Wire G) (e : ℕ → ℕ) A, G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun (f : Claim) g => do
    pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤ forgery W A
/-- The premises leave room for 2^54 steps among 256 machines, 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, and the two
terms are then small. -/
def RoomyQuantum : Prop := ∃ G : Setup, G.n = 256 ∧ 0 < G.maxKeys ∧ Fits G (2 ^ 128 + 2 ^ 32 + 2 ^ 64) (2 ^ 54) ∧ let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  rootTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 46 : ℝ) ∧ addedTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ)
end MoulinMajority.Sealed.Keys
