import MoulinMajority.Adaptive.Light
import MoulinMajority.Sealed.Adaptive.Reduction
/-! # Majority Moulin under the sealed layer, with falls: the claims

The scheme, its budget and its goal are in `Layer`, and the reduction is in `Reduction`. The adversary supplies each draw, copies processes, starts new ones and lets machines fall at
times of its choice. A fall is an adaptive corruption. Let at most f = (T - 1) / 2 members of each committee fall, and let each session have a signer that never falls and whose steps
lie on one line. Then a forgery costs one key-only forgery of stock ML-DSA-65 for each key, as in `Adaptive/Statement`, and the terms of `Sealed/Statement` for guessed keys, tags and
seals and for collisions. A message is excused once one signing set has the approval of one request from each of its members that never fell. A key or a share costs one such forgery too, by a forger that signs a
random message with the found key. Signing fails with chance at most 2^-171, and the two bounds on keys and shares have no term for two messages with one μ. This is the part of Theorem E of
proofs/resets-moulin-majority.md on forgery and secrecy, for batches and six-round phases over ideal pair keys. It holds within the limits of `Layer`, where a fall shows kept shares and
nothing else of the set-up. No set of parties and no good party is guessed.

*Programmed oracles.* All oracles are random, and the reduction programs some of them. This is why the layer adds no term for falls. At a fall the reduction sets values after their use:
the streams under run keys (two answers of 670 MB for a key of 64 bytes), the streams behind dithers, the streams under seals and the hashes of tags. It leads calls under shown pair keys,
hedges, draws, secrets, run keys and seeds to private oracles, and the solver below it writes points of H. The streams of a pair are field elements, so the reduction never has
to produce the bytes behind them.

*Counts.* M counts all steps of the adversary: approvals, starts, copies, inputs and falls. Each is charged one batch, 32 attempts and up to 128 parts in runs, so the caps allow at most 2^59 steps,
where proofs/resets-moulin-majority.md allows 2^79 messages. Calls of H and acts in the game are counted in sum over the game, since one fall can cost calls in
proportion to all steps before it. The bound on the calls is four times the static one. The terms grow with the number of all machines.

*Terms.* The error of the check is that of the game with falls, at most 2^-202 for each part in a run at 128 parties. It is charged on a cap that no premise bounds from above and that is at
least 2^66 at 128 machines and 2^59 steps. At this least cap it is about 2^-136 at T = 128 and 2^-256 at T = 3. The term 2^-133 for each key sums to 2^-110 over
2^23 keys. The terms for ML-KEM, which lead in Table 4 of proofs/resets-moulin-majority.md, are absent, so no figure of that table follows, and the added term
is no margin on bytes. The quantum terms for collisions are cubic in the classical calls, so they are weaker than in that file. With as
many classical calls as calls in superposition, as in Table 4, each is 2^-123 at 2^128 calls and 2^-27 at 2^160, where that table has 2^-218 and 2^-154. The row at 2^180 is void.
These terms alone pass 1 from about 2^256 classical calls on, and in the quantum bounds from about 2^169 calls that are classical or in full depth. The figures on collisions are by hand.

*Quantum form.* `Counted` says that the reductions answer a call of an oracle by at most one call, from lists that they keep. To run them around a quantum adversary needs quantum-accessible memory for these lists, now also
for shown keys, draws and secrets, and private random oracles, which no lemma trades for a standard assumption. No bound has a term for a keyed function in their place.
By hand, one with 256 bits of key would cost about 2^-11 for each signing key at the solver's own work below, and 1 from about 2^88 calls on streams. `Algorithm` names the circuits whose advantages stand in the bounds.

*Work* is not counted, nor are private calls here, and no sampler is joined for the draw of streams that give a stated dither. Work voids the bounds long before the terms do.
`Algorithm/Statement` counts all calls of the solvers, and prices work and memory. The figures of this paragraph are by hand, at 128 machines and 2^59 steps, beside the acts of the set-up.
With indexed tables a solver takes about 2^122.3 steps and 2^103 bytes. This rests on the example prices of `Adaptive/Counted`, which counts for another class of adversaries and is not joined.
Read at the core-SVP estimates for ML-DSA-65, this leaves 2^-35.5 in sum over 2^23 keys at 181.0 bits, and 2^-18.8 at 164.3 bits with a quantum sieve. The second figure takes
these steps as classical, since in superposition they could search the challenges of ML-DSA. The answers to the adversary's calls void this sum from about 2^118 classical calls on streams at 181.0, and from about 2^100 in superposition at 164.3, where 2^128 calls of any kind void it.
The layer as written takes over 2^172 steps, which voids the sum at both estimates and a single key at 164.3. Its appends take 2^140 steps, and its scans for 2^128 calls on streams up to
2^199.6. The simulator for falls as written passes 2^181 steps at 2^64 batches (`Adaptive/Statement`). -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Common Common.Threshold Finset Shared.Games Moulin Moulin.Proof
open MoulinMajority.Adaptive.Sessions (types Room)
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {V : Type} (D : Form G V)

/-- The moves and falls of the reduction in the game. -/
def moves (M₀ M : ℕ) : ℕ := M₀ + 2 ^ 11 * M + 2
/-- A bound on the classical calls of honest code, and on those of the reduction beside the adversary's, for M steps and falls. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 10 * G.n + 2 ^ 19) * (M + 2)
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
/-- The premises: the set-up makes n₀ calls and M₀ other acts, S₀ of them starts, and the adversary n calls and M steps and falls. -/
def Fits (n₀ M₀ S₀ n M : ℕ) : Prop := Room D.driver n₀ M₀ S₀ M ∧ Sized G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258

/-! ## Forgery -/
/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  forgery D A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer D).run A)) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (forgery D A.shadow) (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer D).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- A forgery at any level of the common game is a forgery here, so both bounds hold at each level. -/
def Levels : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (level : Fin 5) A, forgeryAt D level A ≤ forgery D A

/-! ## Keys and shares -/
/-- A place in the list of kept shares, with a secret key, or with the share modulo P or modulo q. -/
inductive Guess | key (no : ℕ) (s : Pair) | modP (no : ℕ) (x : Both Fp) | modQ (no : ℕ) (y : Vec 5 Fq)
variable {D}
/-- A party that has not fallen keeps the share at place no, and its value meets P. -/
def Holds (g : Config (layered D)) (no : ℕ) (P : Vals → Prop) : Prop :=
  ∃ i, ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).1.1[no]?, y.1 = i ∧ P y.2.2
/-- The named secret is right. -/
def found : Goal (layered D) Guess
  | .key no s, g => g.log.pub.1[no]?.elim (pure False) fun key => .ask (.inl (Ora.a key.rho)) fun A => .ret (Finds A key.t s ∧ Holds g no fun _ => True)
  | .modP no x, g => pure (Holds g no fun v => x = both fun k => (v k).1)
  | .modQ no y, g => pure (Holds g no fun v => ∀ k, y k = (v k).2)
/-- The chance of a right secret, within the budget. -/
def exposure (D : Form G V) (A : Threshold.Adversary (layered D) Guess) : ℝ := chance D (fun a g => do pure ((← found a g) ∧ Budget g.log)) A
/-- The place among all stored shares l of the kept share number no. -/
def placeIn (kept : List KeyInfo) (l : List (Party G × KeyInfo)) (no : ℕ) : ℕ :=
  (l.zipIdx.filter (·.1.2 ∈ kept))[no]?.elim l.length (·.2)
def Guess.win (place : ℕ → ℕ) : Guess → Win
  | key no s => .key (place no) s | modP no x => .shareModP (place no) x | modQ no y => .shareModQ (place no) y
/-- The reduction, whose last step names the secret at its place in the game. -/
def exposing (D : Form G V) := (replayer D Guess).comp ({ bare D with last := fun a s => Prod.fst <$>
    (do pure (a.win (placeIn s.1.log.pub.1 (← move (.online .look)).2.2)) : Calls G Win).serve route s.2 } : Common.Layer _ _ Guess _ _ Win)
/-- The forger for key number κ around an adversary B in the game, which signs with a found key, and the chance that signing fails. -/
def resigned (G : Setup) (B : Attacker G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171
/-- Against a classical adversary with n calls. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M pre A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  exposure D A ≤ lossFalls G (fun κ => resigned G ((exposing D).run A) pre κ + fixedPoint c (moves M₀ M)) + addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply Guess), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (exposure D A.shadow) (lossFalls G fun κ => resigned G ((exposing D).run A.shadow) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm v G c M) (addedTerm v G c M)

/-! ## Counts, and the budget -/
/-- The layer L makes one call for each call of the adversary beside its own, and a bounded number of other acts. It answers a call of an oracle by
at most one call, of the game or of a private oracle, with no draw and no change of state. -/
def Counts {α : Type} (L : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Act.Reply (G := G)) Win) : Prop :=
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Act.isOra fun _ => true) 1 L.host ∧ L.Profile Threshold.Move.isOracle Act.isOra (max · 1) ∧
  ∀ n₀ M₀ S₀ M A, G.Fit → Room D.driver n₀ M₀ S₀ M → Sends Threshold.Move.isOracle A M →
    L.Own Threshold.Move.isOracle (onBelow Act.isOra) A (n₀ + own G M) ∧ Sends Act.isOra (L.run A) (moves M₀ M) ∧
    ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Act.isOra (L.run A i) (n + n₀ + own G M)
/-- Both reductions keep these counts. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V), Counts (unlayer D) ∧ Counts (exposing D)
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) x g, (model D).answer (.oracle x) g = .ask x fun y => .ret (y, g)
/-- At most f members of each committee have fallen, and in each session under which a party stepped at most e signers that never fell have steps that fork. -/
def Forked (w : Log (layered D)) (e : ℕ → ℕ) : Prop := G.Bears {j | w.Corrupt j} ∧
  ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
    #{j ∈ t.signers | ¬ w.Corrupt j ∧ ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- A forgery or a right secret with at most f falls and e forked signers in each session, where f + e is below the threshold, lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (e : ℕ → ℕ), G.Fit → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance D (fun f g => do pure ((← forges f g) ∧ Forked g.log e)) A ≤ forgery D A) ∧
  ∀ A, chance D (fun a g => do pure ((← found a g) ∧ Forked g.log e)) A ≤ exposure D A
/-- The reductions over the light simulator have the same advantages, so all four bounds hold with them. -/
def Light : Prop := ∀ (G : Setup) κ (B : Attacker G Win) all pre, G.Fit →
  World.rom.nma65 true (forgerLight G all κ B) = World.rom.nma65 true (forgerFalls G all κ B) ∧
  World.rom.nma65 true (signerLight G κ B pre) = World.rom.nma65 true (signerFalls G κ B pre)
end MoulinMajority.Adaptive.Sealed
