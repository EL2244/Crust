import MoulinMajority.Sealed.Statement
/-! # Majority Moulin under the sealed layer: keys and shares stay secret

The scheme, the budget, the premises and the terms are those of `Sealed/Statement`, whose limits hold here too: all oracles are random, and
the terms for ML-KEM, which lead the added terms in proofs/resets-moulin-majority.md, are absent. The adversary names a place in the public list of kept shares. It wins
with a secret in range for the public vector of the key at that place, or with the share that an honest party keeps there, modulo P
or modulo q. The goal does not ask that the key is protected, so it is wider than `Model.recovered`.

While each session has an honest signer whose steps lie on one line, this costs for each key one key-only forgery of stock ML-DSA-65 with t
shown, by a forger that signs a random message with the found key. Signing fails with chance at most 2^-171. The loss is that
of `MoulinMajority/Statement`: 2^-329 for each run that the caps allow, and for each key the factor 1.07, the power 511/512 and 2^-133, which
leads when advantages are small. The classical bound is empty from about 2^256 calls, and the quantum one from about 2^170 classical
calls or calls in superposition in full depth. The terms of the keys pass 1 sooner, and the reduction as written voids their sum over 2^23 keys within the 2^59 steps (`Sealed/Algorithm`).

A share modulo P is its 2,816 values for the key, without the 128 values for the autocorrelation. It counts only whole: no claim
bounds what leaks of a part of it. Shares come from the set-up and never change. The outputs of a batch, such as nonces and masks,
are not named, nor are pair keys and hedges. The counts cover the reduction to the game, without its private calls and its draws of
streams for a given dither, for which no sampler is joined (`Sealed/Statement`). The finder adds 4,522 calls for each move,
and the signer up to 2^17 passes with 2^18 + 2 calls of H. The control takes no step, meets the caps for one step alone and for shares alone: it shows that each guess can be right, and no
loss of a share outside the budget. -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Common Common.Threshold Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {V : Type} {D : Form G V}

/-- A place in the list of kept shares, with a secret key, or with the share modulo P or modulo q. -/
inductive Guess | key (no : ℕ) (s : Pair) | modP (no : ℕ) (x : Both Fp) | modQ (no : ℕ) (y : Vec 5 Fq)
/-- An honest party keeps the share at place no, and its value meets P. -/
def Holds (g : Config (layered D)) (no : ℕ) (P : Vals → Prop) : Prop :=
  ∃ i, ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).1.1[no]?, y.1 = i ∧ P y.2.2
/-- The named secret is right. -/
def found : Goal (layered D) Guess
  | .key no s, g => g.log.pub.1[no]?.elim (pure False) fun key => .ask (.inl (Ora.a key.rho)) fun A => .ret (Finds A key.t s)
  | .modP no x, g => pure (Holds g no fun v => x = both fun k => (v k).1)
  | .modQ no y, g => pure (Holds g no fun v => ∀ k, y k = (v k).2)
/-- The chance of a right secret, within the budget. -/
def exposure (D : Form G V) (A : Threshold.Adversary (layered D) Guess) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← found a g) ∧ Budget g.log)) A
/-- The place among all stored shares l of the kept share number no. -/
def placeIn (kept : List KeyInfo) (l : List (Party G × KeyInfo)) (no : ℕ) : ℕ :=
  (l.zipIdx.filter (·.1.2 ∈ kept))[no]?.elim l.length (·.2)
def Guess.win (place : ℕ → ℕ) : Guess → Win
  | key no s => .key (place no) s | modP no x => .shareModP (place no) x | modQ no y => .shareModQ (place no) y
/-- The reduction of `Sealed/Reduction`, whose last step names the secret at its place in the game. -/
def exposing (D : Form G V) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) Guess Unit (Move.Reply (G := G)) Win :=
  { unlayer D with last := fun a s => Prod.fst <$>
      (do pure (a.win (placeIn s.1.log.pub.1 (← move (.online .look)).2.2)) : Calls G Win).serve route s.2 }
/-- The forger for key number κ around an adversary B in the game, with the chance that signing fails. -/
def resigned (G : Setup) (B : Adversary G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signer G κ B pre) + 1 / 2 ^ 171

/-- Against a classical adversary with n calls. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M pre A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  exposure D A ≤ loss G (fun κ => resigned G ((exposing D).run A) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply Guess), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (exposure D A.shadow) (loss G fun κ => resigned G ((exposing D).run A.shadow) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm v G c M) (addedTerm v G c M)
/-- This reduction has the counts of the one for forgeries. -/
def SecretCounted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (A : Threshold.Adversary (layered D) Guess), G.Ok →
  Sessions.Room D.driver n₀ M₀ S₀ M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((exposing D).run A i) (n + n₀ + own G M)) ∧ Sends Move.isOra ((exposing D).run A) (moves M₀ M)
/-- It answers a call of an oracle by at most one call, with no draw and no change of state. In its other steps it makes a bounded number
of calls of the game's oracles. -/
def SecretPointwise : Prop := ∀ (G : Setup) (V : Type) (D : Form G V),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (exposing D).host ∧
  (exposing D).Profile Threshold.Move.isOracle Move.isOra (max · 1) ∧
  ∀ n₀ M₀ S₀ M A, G.Ok → Sessions.Room D.driver n₀ M₀ S₀ M → Sends Threshold.Move.isOracle A M →
    (exposing D).Own Threshold.Move.isOracle (onBelow Move.isOra) A (n₀ + own G M)
/-- A right secret with at most e forked signers in each session, where f + e is below the threshold, lies within the budget. -/
def SecretBorne : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (e : ℕ → ℕ) A, G.Ok →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← found a g) ∧ Forked D g.log e)) A ≤ exposure D A
/-- The forger over the light simulator has the same advantage, so both bounds hold with it. -/
def SecretLight : Prop := ∀ (G : Setup) κ (B : Adversary G Win) pre, G.Ok → World.rom.nma65 true (signer G κ B pre) =
  World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => (LightSimulator.finding G true κ).run B (k.1.2, k.2))
/-- The guesses l are right within the budget after the set-up, and the place no holds a share of this key. -/
def Right (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (no : ℕ) (l : List Guess) : Prop :=
  ∃ y ∈ (fixed o ((model D).play G.corrupt fun _ => pure ())).support, y.2.log.pub.1[no]? = some key ∧ Budget y.2.log ∧
    ∀ a ∈ l, fixed o (found a y.2) = .pure True
/-- A control, at chosen oracles. Under the premises, and beside as many corrupt parties as the committee of the share bears, both guesses of a
share can be right. With three honest parties and the key 0, the guess of a key can be right. -/
def SecretCanFall : Prop := (∃ (G : Setup) (D : Form G Unit) (n₀ M₀ S₀ : ℕ) (o : _) (key : KeyInfo) (no : ℕ) (x : Both Fp) (w : Vec 5 Fq),
    Fits D n₀ M₀ S₀ (2 ^ 128) 1 ∧ 0 < G.f key.committee ∧ (G.members key.committee ∩ G.corrupt).card = G.f key.committee ∧
    Right (D := D) o key no [.modP no x, .modQ no w]) ∧
  ∃ (G : Setup) (D : Form G Unit) (o : _) (key : KeyInfo) (no : ℕ), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧
    Right (D := D) o key no [.key no 0]
end MoulinMajority.Sealed
