import MoulinMajority.Statement
import MoulinMajority.Sealed.OnBytes.Reduction
/-! # The sealed process on bytes: the claims for any formats

These are the claims of `Sealed/Statement` for the process that reads bytes, with its own kinds of points. `OnBytes/Statement` carries them to Hash, XOF and PRF.
The scheme and its budget are in `OnBytes/Process`, and the reduction in `OnBytes/Reduction`. The adversary supplies each draw, copies
processes and starts new ones. While each session has an honest signer whose steps lie on one line, a forgery costs a key-only forgery of
stock ML-DSA-65, as in `MoulinMajority/Statement`, and terms for guessed keys, tags and seals and for collisions. The claims here are on
forgery, counted at approval. `OnBytes/SecretClaims` has those on keys and shares.

*Counts.* M counts all steps of the adversary: approvals, starts, copies and inputs. Each step is charged one batch and 32 attempts, so
the caps allow at most 2^59 steps, where proofs/resets-moulin-majority.md allows 2^79 messages. The terms grow with the number of all machines.
Calls of H and moves of the reduction are counted. Calls of its private oracles and its work are not. One private answer is a stream
of 2^25 bytes, the eight streams of a dither, or all streams of a pair, about 670 MB, and a first step reads two of the last for each corrupt machine. The reduction also
draws streams that give a shown dither. By hand this takes about 2^98 steps of work at 2^59 steps, with an exact sampler that is not
joined here (`Sealed/Algorithm`).

*Terms.* The added term is no margin of the layer on bytes: the terms for ML-KEM and its secrets of 32 bytes, which lead the terms of the layer in section 3 of
proofs/resets-moulin-majority.md, are
absent here. The quantum terms for collisions are cubic in the classical calls, so they are weaker than in that file: at 2^128 such calls
each is at least 2^-125, where Table 1 of proofs/resets-moulin-majority.md has 2^-218 in depth 2^32. The quantum bound is empty from about 2^169 calls on, if
these are classical or in full depth. The terms of the keys pass 1 sooner, and the reduction as written voids their sum over 2^23 keys within the 2^59 steps (`OnBytes/Statement`).

*Quantum form.* `Pointwise` says that the reduction answers a call of an oracle by at most one call, from lists that it keeps. To run it
around a quantum adversary needs quantum-accessible memory for these lists and a quantum-secure function for its private oracles.
`OnBytes/Algorithm` reads the forger around it, under the relay from bytes, as a quantum algorithm, where calls are counted and work is not. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Common Common.Threshold Finset
open MoulinMajority.Sessions (types Room)
variable {G : Setup} {V : Type} (D : Form G V)

/-- The moves of the reduction in the game. -/
def moves (M₀ M : ℕ) : ℕ := M₀ + 2 ^ 11 * M + 2
/-- A bound on the classical calls of honest code, and on those of the reduction beside the adversary's, for M steps. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 8 * G.n + 2 ^ 17) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level: pair keys and hedges, draws, secrets, run keys and seeds. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 64 * G.n + 64) * (M + 1)
/-- The root terms at c classical calls of honest code, the set-up and the reduction: searches for a secret of 64 bytes at five levels, charged six times, new
streams under seals, and a search for a sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  6 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions of hashes and nonces, and guessed tags of 32 bytes. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  6 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    6 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 c (1 / 2 ^ 512) + M * G.n / 2 ^ 256
/-- The premises: the set-up makes n₀ calls and M₀ other moves, S₀ of them starts, and the adversary n calls and M steps. -/
def Fits (n₀ M₀ S₀ n M : ℕ) : Prop := G.Ok ∧ Room D.driver n₀ M₀ S₀ M ∧ Clean.Sizes G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258

/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  forgery D level A ≤ loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer D).run A)) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (forgery D level A.shadow) (loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer D).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The same for any program with the gains of such an adversary behind a relay that adds one private call to each call and makes m
calls of its own. -/
def UnforgeableUnder : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h m M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ (2 * (n + d + h) + m) M → ((Gains.quantum n d h).under (· + 1) m).Bounds Threshold.Move.isOracle A →
  Sends Threshold.Move.isOracle A M → let N := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) m; let c := n₀ + own G M
  Near (forgery D level A) (loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer D).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The reduction makes one call for each call of the adversary beside its own, and a bounded number of other moves. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (A : Threshold.Adversary (layered D) (Forgery (types G V))), G.Ok →
  Room D.driver n₀ M₀ S₀ M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((unlayer D).run A i) (n + n₀ + own G M)) ∧ Sends Move.isOra ((unlayer D).run A) (moves M₀ M)
/-- The budget holds if in each session at most e honest signers have steps that fork, where f + e is below the threshold of the
committee. Honest parties step only on tasks that pass their tests. -/
def FewHits : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : Log (layered D)) (e : ℕ → ℕ), G.Ok → (∀ j, w.Corrupt j → j ∈ G.corrupt) →
  (∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → t.Ok ∧
    #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee ∧ G.f t.committee + e t.committee < G.threshold t.committee) → Budget w
/-- In each session under which an honest party stepped, at most e honest signers have steps that fork. -/
def Forked (w : Log (layered D)) (e : ℕ → ℕ) : Prop := ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
  #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- In the game, a forgery with at most e forked signers in each session, where f + e is below the threshold, lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (e : ℕ → ℕ) (level : Fin 5) A, G.Ok →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun f g => do pure ((← (model D).unapproved level f g) ∧ Forked D g.log e ∧ Fed g.log)) A ≤ forgery D level A
/-- The reduction answers a call of an oracle by at most one call, of the game or of a private oracle, with no draw and no change of
state. In its other steps it makes a bounded number of calls of the game's oracles. -/
def Pointwise : Prop := ∀ (G : Setup) (V : Type) (D : Form G V),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (unlayer D).host ∧
  (unlayer D).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ n₀ M₀ S₀ M A, G.Ok → Room D.driver n₀ M₀ S₀ M → Sends Threshold.Move.isOracle A M →
    (unlayer D).Own Threshold.Move.isOracle (onBelow Move.isOra) A (n₀ + own G M)
/-- The forger over the light simulator has the same advantage, so both bounds hold with it. -/
def Light : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) κ A, G.Ok →
  World.rom.nma65 true (lightForger G κ ((unlayer D).run A)) = World.rom.nma65 true (forger G κ ((unlayer D).run A))
end MoulinMajority.Sealed.OnBytes
