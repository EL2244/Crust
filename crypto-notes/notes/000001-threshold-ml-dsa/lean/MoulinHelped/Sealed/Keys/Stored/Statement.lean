import MoulinHelped.Sealed.Keys.Claims
import MoulinHelped.LateNames.Stored.Statement
/-! # Helped Moulin, key runs under the sealed layer: stored shares are consistent

The scheme, the budget, the caps in the goal and the terms are those of `Keys/Layer` and `Keys/Statement`. A committee of N parties bears f static corruptions, where
1 ≤ f < T ≤ N ≤ 128 and 2 f < N. The good party is a signer of a batch, or any party of a key run, old or new. All oracles are random, the KEM is ideal, its calls are counted
classical steps, and the terms of ML-KEM, which can lead in proofs/resets-moulin-majority.md, are absent. Each machine holds a uniform secret hedge and an
honest KEM key, and messages are field elements under any code of
public length up to 2^25 - 48 bytes. The premises are `Room` and at most 2^64 steps, which the term for guessed verdicts needs. No premise bounds the calls or
the caps from above. The caps on identifiers
stand in the goal, and two steps make a new identifier with nobody hit, so an adversary can pass a cap below its steps and end the claims for all keys. `Keys/Stored/More` has the form with no cap. The claims read
the final state of the game, so the adversary names nothing. They cover each share that an honest machine ever stored, in any copy and on any sharing.

*Shares.* While each session has a good party and the caps hold, each key generation has a key, in range, which passes the key test and has the image t.
All sharings that descend from it have one seed ρ and one public vector t, and the shares of members in each lie on polynomials of degree at most f through one value. This value
holds the key with its autocorrelation modulo P and s1 modulo q, one tag key and true tags (`LateNames/Stored/Statement`). So copies of one party store one value under one public
part, and any f + 1 shares of one of these sharings give this key. The tag key is not claimed to be other than 0, uniform or hidden, and tags 0 under the tag key 0 are true. The claim fails with the chance of the game, 2^-329 for each run and 2^-146 for each key that the caps allow, and
the terms of the layer, among them 2^-183 for each step for a guessed verdict. Each step is charged as many runs as there are machines, up to 256. The term of 2^-169 for each run does not occur. `Keys/OneKey` has the part on public keys and on copies at the terms of the layer alone. No hardness
assumption enters, since the KEM is ideal. The proof in proofs/resets-moulin-majority.md needs ML-KEM.

*Names of pair keys.* An honest machine stores only as a member of the committee of the share, and two honest machines that stored under one public part hold one name
of their pair key. This costs the terms of the layer alone, and both events together cost them once (`Keys/Stored/More`). The claim is on names, and `Keys/Stored/Pairs` shows that one name gives one key. It does not say which task the name holds, and it does not
compare names toward corrupt members, those of two copies of one machine, or those of two runs in one committee.

*What is not claimed.* The model has no report, since a process says nothing on its last reply. So no claim says that each honest member has stored once
one of them has passed the last echo, which key consistency in Theorem B of proofs/resets-moulin-majority.md includes. A sharing may lie at one honest machine
alone, and at most f shares bind nothing by
their values. The specification names a sharing by the hash at the store, so one run can have several names. The model joins these under the identifier of the run, and
claims nothing on names, origins or key files. A committee may hold many sharings of one key: the test for an empty disk is left out, so the rule that a second
resharing to one description cannot split a reported sharing is not modelled. The budget and the caps range over all sessions of all keys, where that theorem counts key by key. So one batch
outside the budget voids the claims for each key, and at f = T - 1, beside f corrupt signers, one fork of the honest signer does so. Committees are fixed with their T and f, all have the small
parameter set, no machine sits in two of them, and corruption is static.

*Figures.* At 256 machines, 2^54 steps, 2^64 runs and 2^23 keys the game's terms are about 2^-123. With 2^128 classical calls the whole bound is proved to be at most 2^-119
(about 2^-123 by hand). With 2^128 calls in superposition in 2^32 layers and 2^64 classical calls it is at most 2^-91 (about 2^-94), led by the search for a secret of
32 bytes. About 2^24 steps at one honest machine pass the cap of 2^23 keys and end the claims. At a cap of 2^53 keys, about the most that 2^54 steps
reach, the bounds are about 2^-93 and 2^-91.5 by hand. The classical bound is empty from about 2^256 calls. The quantum one is empty once calls times layers reach 2^254, from about 2^170 classical calls, or once classical
calls times the square of quantum calls reach about 2^509. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup} {W : Wire G}

/-- Each share that an honest machine ever stored. -/
def kept (g : Config (layered W)) : Kept G :=
  (List.finRange G.n).flatMap fun i => if g.log.Corrupt i then [] else (g.state i).2.records.map fun y => (i, y.1, y.2.1)
/-- For some key generation no single key and value with true tags fit all stored shares, within the budget and the caps. -/
def parted : Goal (layered W) Unit := fun _ g => do
  pure ((← (kept g).torn.via fun z => .ask (.inl (.inl z)) .ret) ∧ Budget g.log ∧ Capped g.log)
/-- An honest machine holds a share outside the committee of the share, or two honest machines that stored under one public part do not hold one
name of their pair key. -/
def Unpaired (g : Config (layered W)) : Prop := ∃ i, ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).2.records, i ∉ G.members y.1.committee ∨
  ∃ j ≠ i, ¬ g.log.Corrupt j ∧ ∃ y' ∈ (g.state j).2.records, y'.1 = y.1 ∧ ¬ ∃ h, y.2.2 j = some h ∧ y'.2.2 i = some h
def unpaired : Goal (layered W) Unit := fun _ g => pure (Unpaired g ∧ Budget g.log ∧ Capped g.log)
/-- The chance of a goal. -/
def risk (W : Wire G) (win : Goal (layered W) Unit) (A : Threshold.Adversary (layered W) Unit) : ℝ := (model W).adv (.random (Oracle.law G)) G.corrupt win A

/-- Against a classical adversary with n calls. -/
def Consistent : Prop := ∀ (G : Setup) (W : Wire G) n M A, Room G M → M ≤ 2 ^ 64 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let e := addedTerm (.counted n) G (own G M) M
  risk W parted A ≤ G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + e ∧ risk W unpaired A ≤ e
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def ConsistentQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Unit),
  Room G M → M ≤ 2 ^ 64 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let v := Gains.quantum n d h; let x := rootTerm v G (own G M) M; let e := addedTerm v G (own G M) M
  Near (risk W parted A.shadow) (G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146) x e ∧ Near (risk W unpaired A.shadow) 0 x e
/-- Either event, with forks that the committees bear, lies within the budget. -/
def ConsistentBorne : Prop := ∀ (G : Setup) (W : Wire G) (e e' : ℕ → ℕ) A, G.Ok → Bears G e e' →
  risk W (fun _ g => do pure ((← (kept g).torn.via fun z => .ask (.inl (.inl z)) .ret) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ risk W parted A ∧
  risk W (fun _ g => pure (Unpaired g ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ risk W unpaired A
/-- On each path the list holds a share of machine i under k exactly if a step of i stored under k. -/
def KeptIsStored : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α),
  ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ∀ i k,
    (∃ run x z notes, .step i run x z notes ∈ y.2.log.events ∧ z.stored = some k) ↔ ∃ v, (i, k, v) ∈ kept y.2
/-- The premises leave room for 2^54 steps among 256 machines, with caps of 2^64 runs, 2^23 keys and 2^54 resharings. The whole bounds are then small, for 2^128 classical calls, and for
2^128 calls in superposition in 2^32 layers with 2^64 classical calls. -/
def ConsistentFigures : Prop := ∃ G : Setup, G.n = 256 ∧ G.maxRuns = 2 ^ 64 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 54 ∧ Room G (2 ^ 54) ∧
  G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 119 : ℝ) ∧
  let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  (√(G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + addedTerm v G (own G (2 ^ 54)) (2 ^ 54)) + rootTerm v G (own G (2 ^ 54)) (2 ^ 54)) ^ 2 ≤ (1 / 2 ^ 91 : ℝ)
end MoulinHelped.Sealed.Keys
