import Gyre.Party.Quantum.Statement.Translator
import Gyre.Party.Quantum.Statement.Seeds
import Quantum.Lift.Statement.Lift
/-! # The party on bytes against quantum queries to cSHAKE256

The chain of `Gyre.Party.Statement.Claim` with no count of calls of the hash: seeds by three uses of the game Hide (`Drawn.SeedsBy`), the
translator up to a collision among honest digests (`TranslatesBy`), and the bounds of `Gyre.Keyed.Quantum` and `Gyre.Band.Keyed.Quantum`.
A quantum adversary queries the hash in superposition and makes all other moves classically.

Scope: one record, either width of masks, at most `f < T / 2` of `N ≤ 128` parties corrupt from the start, ordinary forgery under a key on
an honest disk, and approvals as the excuse. The labels of cSHAKE256 are random functions, and link seeds are drawn. The bound ends at
the signer on ideal draws that shows all of `t` and makes at most `L ≥ 6` passes (FIPS 204 allows 814 or more). No claim here goes on to `t₁`
alone or to FIPS 204 as written. `κ` is tied to ML-DSA-87 and ML-KEM-1024 by the premise `Sizes` alone. `NG` caps key generations and `N` attempts.

Each term of a hard problem is a mean over the translator's private table `g`, which has a value for each input below `2^64` bytes. The circuits
of `StaysQuantum` hold `g` at no charge, and a query reads one value of it beside one typed value. The solvers also hold the private random
oracles of `Gyre.Keyed.Quantum.Statement.Stays`, with the limits listed there. `Gyre.Prf.Bytes` puts PRFs in place of the table and the oracles. -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Gyre.Party.Bridge Quantum
open scoped BigOperators
open Gyre.Keyed (forger distinguisher)
open Gyre.Keyed.Typed.Lifted (busy chained parted sizes rooted online)
variable {p : Setup} (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat)

/-- The terms of the identity signatures and of the KEM, for a typed adversary. -/
def linkTerms (wide : Bool) (𝒯 : Gyre.Keyed.Typed.Adversary p (prims κ)) (NG N : ℕ) : ℝ :=
  let π := prims κ; let B := Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N 𝒯
  ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ y ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (distinguisher p.C B y.1 y.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure
/-- The terms of ML-DSA-65, of its MLWE instance for short masks and of ExpandA, with `2^-299` for each key generation and attempt. -/
def keyTerms (wide : Bool) (𝒯 : Gyre.Keyed.Typed.Adversary p (prims κ)) (NG N L : ℕ) : ℝ := let W := World.plain H E
  if wide then ∑ g ∈ range NG, W.euf65 true L (Band.toStock W L (Band.Keyed.Lifted.banded enc (mat E) H E g N 𝒯)) +
      NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)
  else ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (online enc (mat E) H E g N 𝒯)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (online enc (mat E) H E g N 𝒯) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299)
/-- The root of `win` is at most the root of the typed bound with `e₁`, the gains `e` and the collisions of secrets and of fresh bytes in `Drawn.guessed` added,
plus the gains `y`. Here `e₁` is the gain in
collisions, `(x, e₂)` in hiding batch keys, `e₃` in hash chains, and `(y, e)` in hiding seeds. -/
def Under (win : ℝ) (wide : Bool) (p : Setup) (Ends : Rho → Prop) (𝒜 : Adversary) (NG N L a G : ℕ) (e₁ x e₂ e₃ : ℝ) (y e : Fin 3 → ℝ) : Prop :=
  let 𝒯 g := translatorOn (p := p) κ wide H E Ends g 𝒜
  Near win ((𝔼 g, linkTerms κ H E wide (𝒯 g) NG N) + rooted p (movesOf p a G) e₁ x e₂ e₃ (𝔼 g, keyTerms κ H E wide (𝒯 g) NG N L))
    (y 0 + y 1 + y 2) (e₁ + e 0 + e 1 + e 2 + Drawn.guessed p 0 a)
/-- The chance of a forgery in the game on bytes. -/
def forged (wide : Bool) (p : Setup) (Ends : Rho → Prop) (𝒜 : Adversary) (NG N : ℕ) : ℝ :=
  Party.game p κ (fun g => machine (Party.oracles κ g) H E Ends wide) H E NG N 𝒜
/-- What the claims ask of the setup, the primitives and the counts. -/
def Premises (wide : Bool) (p : Setup) (κ : Fixed) (L a : ℕ) : Prop :=
  p.Ok ∧ CodedFor wide p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Sizes κ ∧ a < 2 ^ 64 ∧ 6 ≤ L
/-- For each adversary, at its own gains in the games on the hash. -/
def ByRules : Prop := ∀ wide (p : Setup) κ H E Ends (𝒜 : Adversary) (NG N L a F G : ℕ) (e₁ x e₂ e₃ : ℝ) (y e : Fin 3 → ℝ), Premises wide p κ L a →
  0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → (∀ i, 0 ≤ y i ∧ 0 ≤ e i) → Meets p κ 𝒜 a F G e₁ x e₂ e₃ → Drawn.Hides p 𝒜 a y e →
  Under κ H E (forged κ H E wide p Ends 𝒜 NG N) wide p Ends 𝒜 NG N L a G e₁ x e₂ e₃ y e
/-- The gains of a quantum adversary in collisions and in hash chains, at the counts of the translator. -/
def collided (p : Setup) (q d h a F G : ℕ) : ℝ := let c : ℝ := 2 * busy p * movesOf p a G + 2 * own p a F
  min (collisionBound (3 * q + 2 * h) (3 * d + 2 * h) c (1 / 2 ^ 512)) (collisionBound (3 * q) (3 * d) (c + 2 * h) (1 / 2 ^ 512))
def linked (p : Setup) (κ : Fixed) (q d h a F G : ℕ) : ℝ :=
  let n : ℝ := chained p (prims κ) * movesOf p a G + own p a F; let m : ℝ := parted p * movesOf p a G + own p a F
  min (chainBound (sizes p (prims κ)) (Late.share p) (q + h) (d + h) n m) (chainBound (sizes p (prims κ)) (Late.share p) q d (n + h) (m + h))
/-- `Under` at the gains of an adversary with `q` queries in `d` layers and `h` classical calls of the hash. -/
def Quantumly (win : ℝ) (wide : Bool) (p : Setup) (Ends : Rho → Prop) (𝒜 : Adversary) (NG N L a F G q d h : ℕ) : Prop :=
  Under κ H E win wide p Ends 𝒜 NG N L a G (collided p q d h a F G) (2 * √(d * q / 2 ^ 256)) ((own p a F + h) / 2 ^ 256) (linked p κ q d h a F G)
    (fun i => 2 * √(d * q * Drawn.masses p a i)) fun i => h * Drawn.masses p a i
/-- A quantum adversary with `a` other moves, and deliveries within `F` and `G`. -/
def AgainstQuantum : Prop := ∀ wide (p : Setup) κ H E Ends (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig)) (NG N L a F G q d h : ℕ),
  Premises wide p κ L a → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  Quantumly κ H E (forged κ H E wide p Ends A.shadow NG N) wide p Ends A.shadow NG N L a F G q d h
/-- The game answers a call of the hash from its table, with no draw and no change of state, so `Quantum.Born` applies. -/
def Tables : Prop := ∀ (p : Setup) (κ : Fixed) (g : Table) (M : Machine) ids links,
  Law.Pointwise isHash (fun _ : Empty => false) 0 (Party.answer p κ g M ids links)
/-- The code of `translatorOn`. -/
def code (wide : Bool) (Ends : Rho → Prop) (g : Table) : Code (List Bytes) Move.Reply (Bytes × Bytes × Sig) (Gyre.Keyed.Public p.N (prims κ)) (Replies p κ)
    (Gyre.Keyed.Digest × Bytes × Sig) := ⟨Gyre.Keyed.Public p.N (prims κ) × Desk p, fun k => pure (keysOf κ k, k, .empty),
  fun x s => (fun r => (r.1, s.1, r.2)) <$> (answerQ κ wide H E Ends s.1 x s.2).via fun | .inl y => call y | .inr y => pure (g y),
  fun a _ => pure (digestOf a.1, a.2)⟩
/-- The translator around a quantum adversary is a quantum adversary of the typed game: the adversary's own circuit inside that code, with
the same queries and layers, one typed value for each query, and the translator's classical calls added. -/
def StaysQuantum : Prop := ∀ wide (p : Setup) κ H E Ends (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig)) (a F G q d h : ℕ) g y,
  p.Ok → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let B := (A.inside (code (p := p) κ H E wide Ends g)).trimmed Sum.isLeft y (own p a F + h)
  B.Caps Sum.isLeft 1 q d (own p a F + h) ∧ ∀ k, Same (translatorOn κ wide H E Ends g A.shadow k) (B.shadow k) ∧
    Law.Calls Sum.isRight (B.shadow k) (movesOf p a G)
/-- The terms of the bound are those of that circuit, so `Joins` and `Asks` of `Gyre.Keyed.Quantum` and of `Gyre.Band.Keyed.Quantum` name each solver
as a circuit around it, and count its calls at `own p a F + h` classical calls and `movesOf p a G` moves. -/
def Joins : Prop := ∀ wide (p : Setup) κ H E Ends (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig)) (NG N L a F G q d h : ℕ) g y,
  p.Ok → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let B := (A.inside (code (p := p) κ H E wide Ends g)).trimmed Sum.isLeft y (own p a F + h)
  let 𝒯 := translatorOn (p := p) κ wide H E Ends g A.shadow
  linkTerms κ H E wide 𝒯 NG N = linkTerms κ H E wide B.shadow NG N ∧ keyTerms κ H E wide 𝒯 NG N L = keyTerms κ H E wide B.shadow NG N L
/-- At 17 of 25 with 8 corrupt parties, against `2^96` queries at any depth, `2^55` moves and frames, and `2^77` times nine bytes, which give about
`2^46` signatures (at about `2^9` frames each, estimated): the terms of links double, those of the key grow fourfold, and the hash adds `2^-58`. The two steps
that hide keys of 256 bits lead, and together they are void from `d q = 2^252` on. The bound is void, by a search among challenges (an estimate), once `4 NG d q` nears `2^225`. The translator makes under `2^64` moves. The identity
forgers' count of signatures, `26` times that, stays under `2^64` for `a + G ≤ 2^51`. -/
def Sized : Prop := ∀ (p : Setup) κ H E (win : ℝ) wide Ends (𝒜 : Adversary) (NG N L a F G q d h : ℕ), p.N = 25 → p.T = 17 → p.f = 8 →
  p.rows ≤ 2 ^ 21 → p.procs ≤ 2 ^ 64 → q ≤ 2 ^ 96 → d ≤ 2 ^ 96 → h ≤ 2 ^ 96 → a ≤ 2 ^ 55 → G ≤ 2 ^ 55 → F ≤ 2 ^ 77 →
  let 𝒯 g := translatorOn (p := p) κ wide H E Ends g 𝒜
  let P := 𝔼 g, linkTerms κ H E wide (𝒯 g) NG N; let b := 𝔼 g, keyTerms κ H E wide (𝒯 g) NG N L
  movesOf p a G ≤ 2 ^ 64 ∧ own p a F ≤ 2 ^ 95 ∧
    (0 ≤ b → Quantumly κ H E win wide p Ends 𝒜 NG N L a F G q d h → win ≤ 2 * max P 0 + 4 * b + 1 / 2 ^ 58)
end Gyre.Party.Lifted
