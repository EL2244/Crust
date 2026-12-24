import MoulinMajority.Live.Packed.Statement
import MoulinMajority.Live.Thief.Statement
import MoulinMajority.Statement
/-! # A control: signers that run the last round alone lose the game on forgery

In the broken scheme a signer with a ready batch sends its share of y + c s₁ for each challenge c of 49 signs that the coordinator names, on any
attempt, void or not. No request, echo, pick, test or mark on the attempt comes first. The network of Live/Packed makes a key, in up to 256 runs, and
one batch, packed where the rule packs. The coordinator names two challenges that differ in one sign, on one attempt. Half the difference of
a signer's answers is its share of s₁ modulo q. From f + 1 honest signers it forms the key with t, and signs a new message as in Live/Thief.
The verdict is that of MoulinMajority/Statement, and the oracles are random.

Limit. The control does not isolate the reuse of a nonce. No control drops one rule alone and ends in a forgery. -/
noncomputable section
namespace MoulinMajority.Live.Reuse
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Thief (sign OneMore)
variable {G : Setup}

/-- The share of y + c s₁ for attempt τ, as in the last round of signing, from party j's first ready batch under the key. -/
def response (key : KeyInfo) (τ : ℕ) (c : Fin 256 → ℤ) (s : State G) (j : Party G) : Vec 5 Fq :=
  (s.runs.find? fun a => a.party = j ∧ ∃ p, a.result = some (some p) ∧ p.key = key).elim 0 fun a k =>
    (a.own.2 (.nonce τ) k).2 + scale c (fun k => (a.own.2 .key k).2) k
/-- A challenge has 49 signs and is 0 elsewhere. -/
def Ball (c : Fin 256 → ℤ) : Prop := (∀ k, |c k| ≤ 1) ∧ #{k | c k ≠ 0} = 49
/-- Two challenges that differ in the first sign. -/
def signs (b : ℤ) (k : Fin 256) : ℤ := if k = 0 then b else if k < 49 then 1 else 0
/-- A move of Model/Game, a challenge for the signers, or a look at the lengths of the messages of sessions, which are public. -/
inductive Act (G : Setup) | move (x : Move G) | challenge (key : KeyInfo) (τ : ℕ) (c : Fin 256 → ℤ) | lengths
abbrev Act.Reply : Act G → Type | move x => x.Reply | challenge .. => Party G → Vec 5 Fq | lengths => List ℕ
def Act.answer : (x : Act G) → GameState G → X (x.Reply × GameState G)
  | move x, z => host (mode realHooks fun _ _ _ => pure 0) x z
  | challenge key τ c, z => pure (if Ball c then response key τ c z.2 else 0, z)
  | lengths, z => pure (z.2.sessions.map (·.2.2.1.length), z)
/-- The game on forgery, for the broken scheme. -/
def broken (G : Setup) : Game Unit (Act.Reply (G := G)) Win :=
  .on Ora.law (pure ((), GameState.init)) Act.answer fun o z => KeyOnly.stock false false o z.2
/-- An adversary of Model/Game, which names no challenge and does not look at lengths. -/
def plain {α : Type} (A : Adversary G α) : Unit → Prog (Act G) Act.Reply α := fun u => (A u).via fun x => call (Act.move x)
/-- The key from shares of s₁ modulo q, the matrix and t. -/
def keyOf (R : Finset (Party G)) (A : Mat) (t : Vec 6 Fq) (x : Party G → Vec 5 Fq) : Pair :=
  let s₁ : Vec 5 Fq := fun k => ∑ j ∈ R, (weight G.point R j 0).2 * x j k; (centred s₁, centred (t - A.app s₁))
/-- The network with one batch, two challenges on attempt 0, and at most N attempts to sign with the key. -/
def forger (D : Driver G) (R : Finset (Party G)) (N : ℕ) : Unit → Prog (Act G) Act.Reply Win := fun u => do
  let key := (← plain (network D 1) u).1.1
  let x := (2⁻¹ : Fq) • ((← call (Act.challenge key 0 (signs 1))) - (← call (Act.challenge key 0 (signs (-1)))))
  let m : Bytes := List.replicate ((← call Act.lengths).sum + 1) 0
  let no := (← call (Act.move (.online .look))).2.2.findIdx (·.2 = key)
  let σ ← (call (Ora.a key.rho) >>= fun A => sign (G := G) (.keygen key.committee) key.rho A (keyOf R A key.t x) m N).via
    fun z => call (Act.move (.online (.ora z)))
  pure (σ.elim (.key 0 0) (.forged no m))

/-- With neither move the game is the game on forgery. -/
def Same : Prop := ∀ (G : Setup) (A : Adversary G Win), (broken G).chance (plain A) = MoulinMajority.forgery G A
/-- **At 17 of 25 with 8 corrupt**, within the caps of the bounds, on a batch in five slots, the forger wins in 2^22 attempts but for 2^-10. -/
def AtCaps : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧ G.n = 25 ∧ #(G.members 0) = 25 ∧ G.threshold 0 = 17 ∧ #(G.members 0 ∩ G.corrupt) = 8 ∧
  (∀ key : KeyInfo, key.committee = 0 → Packed.first key 32 = (.batch (G.members 0) key ⟨32, 5, 17⟩ : Task G)) ∧ ∃ R, OneMore G 0 R ∧
  ∀ search, 1 - (1 / 2 ^ 10 : ℝ) ≤ (broken G).chance (forger (Packed.driver 0 256 32 search) R (2 ^ 22))
end MoulinMajority.Live.Reuse
