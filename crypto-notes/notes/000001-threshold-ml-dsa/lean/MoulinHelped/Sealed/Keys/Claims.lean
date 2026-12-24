import MoulinHelped.Sealed.Keys.Statement
import MoulinHelped.LateNames.Statement
/-! # Helped Moulin under the sealed layer, with key generation and resharing: unforgeability

The scheme, its budget and its goal are in `Keys/Layer`, the reduction in `Keys/Reduction`, and the terms in `Keys/Statement`. The adversary
supplies each draw, copies processes, and starts each run on any sharing that a party ever stored. While each session has a good party and
the caps hold, a forgery costs, for each key that the cap allows, 1.07 times the power 511/512 of the advantage in key-only forgery of stock ML-DSA-65,
as in `LateNames/Statement`, and terms for guessed keys, coins, tags,
seals and verdicts and for collisions. A committee of N parties bears f corrupt parties, where 1 ≤ f < T and 2 f < N ≤ 128, with the small
parameter set. Committees are fixed and disjoint, a resharing goes to another committee, and each machine has a uniform secret hedge and an
honest key of an ideal KEM. No claim bears on a refresh, on erasure or on a machine that falls later, and `Keys/Stored` has the consistency of stored shares. Approvals
excuse a message under their own public key alone. `Keys/OneKey` says that one identifier gives one public key, and `Keys/Secret` has the claims
on keys and shares.

*Budget.* The good party is a signer of a batch, or any party of a key generation or a resharing, old or new. The budget ranges over all sessions of all keys, so one session outside it voids the
claims for each key of the game, where the proof in proofs/resets-moulin-majority.md counts key by key. At f = T - 1, the case of each size in the cost table of the
specification, `Borne` bears no fork of a signer, and f forks among the parties that store in a key run, or any number of them in a resharing where no
honest old party forks. There is no clock, and no party erases.

*Counts.* M counts all steps of the adversary: approvals, starts, copies, inputs and calls of the KEM. Each step is charged one batch,
32 attempts and one run for each machine, up to 256. So the caps allow at most 2^59 steps, where that proof allows 2^79 messages. The
premises allow at most 2^23 identifiers of key generation. This cap stands in the goal, and key runs need no approval. So about 2^24 steps at
one honest machine end the claims for all keys, with no party hit. A cap K on keys is both the number of terms in the sum, 23 bits at 2^23, and the
end of the claims after about 2 K + 2 such steps. By hand, with batches of 32 and one attempt for each phase, 2^59 steps give about 2^54
signatures in all at 2 of 3 and 2^50 at 34 of 100. Calls of H and moves of the reduction are counted. Calls of its private
oracles and its work are not, and a reply to round 1 reads two answers of about 670 MB for each corrupt machine and each changed
ciphertext. The reduction also draws eight streams that give a shown dither, with no sampler joined. The forger over the light simulator has the same advantage (`LateNames/Light`).

*Terms.* A run costs 2^-169 in `loss`, at least 2^-102 in all at 2^59 steps and 256 machines, beside 2^-133 for each key, so 2^-110 at 2^23 keys.
No premise bounds the cap on runs from above. Guessed verdicts cost 2 M / 2^183. An encapsulation is a counted classical step, so no offline
search for coins occurs. The terms for ML-KEM and the cap on ciphertexts, which proofs/resets-moulin-majority.md has, are absent, and the added
term is no margin of the layer on bytes. The classical bound is empty from about 2^256 calls on. The root term is led by the secret of 32
bytes: it is about 2^-47 at 2^128 calls in 2^32 layers, and the quantum claims are empty once calls times layers reach 2^254. At the generic price of a search,
4DQ/2^225 at two calls in two layers for each call, the key-only term over 2^23 keys is about 2^-38 at these counts and 1 from about 2^198 (by hand). By the
linear rule for lattice attacks in security/margins.md, a heuristic that counts gates, this term leads: about 2^-35 at 2^128 classical calls and 2^-20 in depth
2^40 gates (2^-19 at two calls for each call), void from about 2^162 and 2^147 calls, or 2^140 and 2^125 at the work that `Keys/Algorithm` gives for indexed tables. As written the reduction voids this sum within the 2^59 steps. The terms for
collisions grow as the sum of layers and classical calls times the square of all calls, so the quantum claim on forgery is also empty from about 2^169 classical
calls on, or once classical calls times the square of quantum calls reach about 2^508, and the other quantum claims at about 2^170 and 2^509.

*Quantum form.* `Pointwise` says that the reduction answers a call of an oracle by at most one call, from lists that it keeps. To run it
around a quantum adversary needs quantum-accessible memory for these lists.
`Keys/Algorithm` names the circuit whose advantage is the term of the bound, where calls are counted and work is not. It keeps private
oracles that no lemma trades for a standard assumption, so it is not a forger beside H alone. At 2^128 calls in 2^32 layers each chance up
to 2^-94 meets the bound (`Floors` in `Keys/Secret`). -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Common Common.Threshold Finset

/-- The premises for n calls and M steps. -/
def Fits (G : Setup) (n M : ℕ) : Prop := Room G M ∧ Clean.Sizes G (moves M) ∧ n + own G M ≤ 2 ^ 258
/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (W : Wire G) n M A, Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let c := n + own G M
  forgery W A ≤ M / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
    addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Claim),
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (forgery W A.shadow) (M / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer W).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The reduction answers a call of an oracle by at most one call, of the game or of a private oracle, with no draw and no change of
state. In its other steps it makes a bounded number of calls of the game's oracles. -/
def Pointwise : Prop := ∀ (G : Setup) (W : Wire G), Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (unlayer W).host ∧
  (unlayer W).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ M A, G.Ok → Sends Threshold.Move.isOracle A M → (unlayer W).Own Threshold.Move.isOracle (onBelow Move.isOra) A (own G M)
/-- At most e honest signers fork in each batch, and at most e' honest parties in each key generation. In a resharing at most e honest old
parties fork, or at most e' honest new ones. Each count reads the committee of these parties. Helpers may all fork. -/
def Forked {G : Setup} {W : Wire G} (w : Log (layered W)) (e e' : ℕ → ℕ) : Prop := ∀ t rid, Ran w t rid → match t with
  | .batch _ key _ => #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e key.committee
  | .keygen ρ => #{j ∈ G.members ρ \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e' ρ
  | .reshare S key ρ => #{j ∈ S \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e key.committee ∨ #{j ∈ G.members ρ \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e' ρ
/-- In each committee f + e is below the threshold, and f + e' is below the number of parties. -/
def Bears (G : Setup) (e e' : ℕ → ℕ) : Prop := ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ ∧ G.f ρ + e' ρ < #(G.members ρ)
/-- Each set-up bears T - 1 - f forked signers of a batch and f forked parties of a key run. In the game, a forgery with forks that the
committees bear lies within the budget. -/
def Borne : Prop := ∀ (G : Setup), G.Ok → Bears G (fun ρ => G.threshold ρ - 1 - G.f ρ) G.f ∧ ∀ (W : Wire G) (e e' : ℕ → ℕ) A, Bears G e e' →
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun (f : Claim) g => do
    pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ forgery W A
/-- The premises leave room for 2^54 steps among 256 machines, 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, and the two
terms are then small. -/
def RoomyQuantum : Prop := ∃ G : Setup, G.n = 256 ∧ 0 < G.maxKeys ∧ 0 < G.maxReshares ∧ Fits G (2 ^ 128 + 2 ^ 32 + 2 ^ 64) (2 ^ 54) ∧ let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  rootTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 46 : ℝ) ∧ addedTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ)
end MoulinHelped.Sealed.Keys
