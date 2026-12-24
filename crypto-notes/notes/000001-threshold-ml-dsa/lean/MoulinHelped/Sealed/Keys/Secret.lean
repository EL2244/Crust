import MoulinHelped.Sealed.Keys.Claims
import MoulinHelped.LateNames.Light.Statement
/-! # Helped Moulin under the sealed layer, with key runs: keys and shares stay secret

The scheme, the budget, the caps, the premises and the terms are those of `Keys/Claims`, whose limits hold here too: all oracles are random, each machine
has a uniform secret hedge and an honest key of the KEM, which is ideal, its calls are counted classical steps, and the terms of ML-KEM are absent. The caps stand in the goal, so about 2^24 steps
with no approval end the claims for all keys. The adversary names a sharing by its public part. It wins with a secret in range for the public
vector of a sharing that an honest party stored, or with a share that an honest party ever stored, modulo P or modulo q.

*The bound.* While each session has a good party and the caps hold, this costs for each key one key-only forgery of stock ML-DSA-65 with t shown,
by a forger that signs a random message with the found key. Signing fails with chance at most 2^-171. The loss is that of `MoulinHelped/Statement`:
2^-329 + 2^-169 for each run that the caps allow, at least 2^-102 at 2^59 steps and 256 machines, where no premise caps the runs from above, and for
each key the factor 1.07, the power 511/512 and 2^-133, so 2^-110 at 2^23 keys. The terms of the layer come beside it (`Floors`). Guessed verdicts cost
2 M / 2^183. The added term holds n / 2^256 and 2^17 M^2 / 2^256, so it is at least 2^-128 at 2^128 classical calls and 2^-121 at 2^59 steps. At 2^128 calls in 2^32 layers each chance up to 2^-94
meets the quantum bound. The classical bound is empty from about 2^256 calls. The quantum one is empty once calls times layers reach 2^254,
from about 2^170 classical calls, or once classical calls times the square of quantum calls reach about 2^509. The terms of the keys pass 1 sooner, and the reduction as written voids their sum over 2^23 keys within the 2^59 steps (`Keys/Algorithm`). `SecretQuantumByFinder` has the quantum bound
from recovery of the key, with no step that signs.
`Keys/Algorithm` joins the terms to circuits over each simulator, which keep private oracles that no lemma trades for a standard assumption. So neither
quantum bound ends at a solver beside H alone, and the step that signs is not shown to be a quantum algorithm.

*What is not covered.* Corruption is static, no machine sits in two committees, and a resharing to the same committee is refused. So an old
share stays with an honest machine for good, and no claim bears on a refresh, on erasure or on a machine that falls after a resharing. A share
modulo P is its 2,816 values for the key, without the 128 values for the autocorrelation, and a share modulo q is its 1,280 values for s1.
It counts only whole: no claim bounds what leaks of a part of it. The lasting MAC key, its shares and the tags on stored shares are not named, nor
are values that a run holds and has not stored, the outputs of a batch, wide integers, pair keys and hedges. The counts cover the reduction to the game, without its private calls and its draws of streams
for a given dither, for which no sampler is joined. The finder adds 4,522 calls for each move, and the signer up to 2^17 passes with
2^18 + 2 calls of H. The controls are in `Secret/Control`. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority
open Classical Common Common.Threshold Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {W : Wire G}

/-- A stored sharing with a secret key, or a party and a sharing with the party's share modulo P or modulo q. -/
inductive Guess (G : Setup)
  | key (k : KeyInfo) (s : Pair) | modP (i : Party G) (k : KeyInfo) (x : Both Fp) | modQ (i : Party G) (k : KeyInfo) (y : Vec 5 Fq)
/-- Party i is honest and has stored a share with the public part k, whose value meets P. -/
def Keeps (g : Config (layered W)) (i : Party G) (k : KeyInfo) (P : Vals → Prop) : Prop :=
  ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).2.records, y.1 = k ∧ P y.2.1
/-- The named secret is right. -/
def found : Goal (layered W) (Guess G)
  | .key k s, g => .ask (.inl (.inl (Ora.a k.rho))) fun A => .ret (Stored g.log k ∧ Finds A k.t s)
  | .modP i k x, g => pure (Keeps g i k fun v => x = both fun c => (v c).1)
  | .modQ i k y, g => pure (Keeps g i k fun v => ∀ c, y c = (v c).2)
/-- The chance of a right secret, within the budget and the caps. -/
def exposure (W : Wire G) (A : Threshold.Adversary (layered W) (Guess G)) : ℝ :=
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Capped g.log)) A
/-- The place in the game's list l of a share that stands for the sharing k, held by party i if one is named. -/
def Dict.place (d : Dict G) (same : Bool) (l : List (Party G × KeyInfo)) (i : Option (Party G)) (k : KeyInfo) : ℕ :=
  if k ∈ d.stored then l.findIdx fun x => decide (x.2 = d.key same k ∧ ∀ j ∈ i, x.1 = j) else l.length
def Guess.win (place : Option (Party G) → KeyInfo → ℕ) : Guess G → Win
  | key k s => .key (place none k) s | modP i k x => .shareModP (place (some i) k) x | modQ i k y => .shareModQ (place (some i) k) y
/-- The reduction of `Keys/Reduction`, whose last step names the secret at its place in the game. -/
def exposing (W : Wire G) : Common.Layer (Start W) (Threshold.Move.Reply (S := layered W)) (Guess G) Unit (Move.Reply (G := G)) Win :=
  { unlayer W with last := fun a s => Prod.fst <$> ((fun l => a.win (s.1.2.place false l)) <$> stores).serve route s.2 }
/-- The forger for key number κ around an adversary B in the game with late names. It signs a random message with the found key. -/
def signerLate (G : Setup) (κ : ℕ) (B : Adversary G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) (k.1.2, k.2)
/-- Its advantage, with the chance that signing fails. -/
def resigned (G : Setup) (B : Adversary G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerLate G κ B pre) + 1 / 2 ^ 171

/-- Against a classical adversary with n calls. -/
def Secret : Prop := ∀ (G : Setup) (W : Wire G) n M pre A, Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let c := n + own G M
  exposure W A ≤ M / 2 ^ 183 + loss G (fun κ => resigned G ((exposing W).run A) pre κ + fixedPoint c (moves M)) + addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def SecretQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply (Guess G)), Fits G (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (exposure W A.shadow) (M / 2 ^ 183 + loss G fun κ => resigned G ((exposing W).run A.shadow) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm v G c M) (addedTerm v G c M)
/-- The same from recovery of the key by the finder alone. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (W : Wire G) n d h M
  (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply (Guess G)), Fits G (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (exposure W A.shadow) (M / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing W).run A.shadow))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- This reduction has the counts of the one for forgeries. -/
def SecretCounted : Prop := ∀ (G : Setup) (W : Wire G) n M (A : Threshold.Adversary (layered W) (Guess G)), G.Ok →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((exposing W).run A i) (n + own G M)) ∧ Sends Move.isOra ((exposing W).run A) (moves M) ∧
    Probed.Tests ((exposing W).run A) M
/-- It answers a call of an oracle by at most one call, with no draw and no change of state. In its other steps it makes a bounded number
of calls of the game's oracles. -/
def SecretPointwise : Prop := ∀ (G : Setup) (W : Wire G),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (exposing W).host ∧
  (exposing W).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ M A, G.Ok → Sends Threshold.Move.isOracle A M → (exposing W).Own Threshold.Move.isOracle (onBelow Move.isOra) A (own G M)
/-- A right secret with forks that the committees bear lies within the budget. -/
def SecretBorne : Prop := ∀ (G : Setup) (W : Wire G) (e e' : ℕ → ℕ) A, G.Ok → Bears G e e' →
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← found a g) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ exposure W A
/-- The finder over the light simulator has the same advantages, with the step that signs and without, so the three bounds hold with it. -/
def SecretLight : Prop := ∀ (G : Setup) κ (B : Adversary G Win) pre, G.Ok → World.rom.nma65 true (signerLate G κ B pre) =
  World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => (LightSimulator.findingLate G true κ).run B (k.1.2, k.2)) ∧
  KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover ((LightSimulator.findingLate G true κ).run B)
/-- On each path, for each sharing that the log shows as stored, some honest party holds a record with its public part. -/
def StoredIsKept : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α),
  ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ∀ k, Stored y.2.log k → ∃ i, Keeps y.2 i k fun _ => True
/-- Lower bounds on the terms of the layer and on the term for runs, here and in `Keys/Claims`. They are floors of the bounds and no attacks. -/
def Floors : Prop := (∀ (G : Setup) M, (1 / 2 ^ 128 : ℝ) ≤ addedTerm (.counted (2 ^ 128)) G (own G M) M) ∧
  (∀ (G : Setup) n, 1 ≤ n → (1 / 2 ^ 121 : ℝ) ≤ addedTerm (.counted n) G (own G (2 ^ 59)) (2 ^ 59)) ∧
  (∀ (G : Setup) h c M, (1 / 2 ^ 47 : ℝ) ≤ rootTerm (Gains.quantum (2 ^ 128) (2 ^ 32) h) G c M) ∧
  ∀ (G : Setup) (M : ℕ) (x : ℕ → ℝ), Room G M → 256 ≤ G.n → (∀ κ, 0 ≤ x κ) → (M : ℝ) / 2 ^ 161 ≤ loss G x
end MoulinHelped.Sealed.Keys
