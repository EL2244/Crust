import Gyre.Keyed.Quantum.Statement.Simulator
import Common.OracleGames.Statement.Rules
import Quantum.Statement.Looks
import Quantum.Lift.Statement.Lift
/-! # The typed party against quantum queries to cSHAKE256

The oracle enters the bound through three games alone: a collision among honest calls, hiding of keys, and hash chains. So the bound
holds for each adversary at its own gain in these games. A quantum adversary queries the oracle in superposition and drives the
parties by classical moves. It enters as its shadow. The hash `H` of FIPS 204 and ExpandA are fixed functions. What stays ideal is
listed in `Gyre.Keyed.Statement.Typed`. Among these are the seeds, which are drawn uniformly here. With seeds of 256 bits that the code
expands, one more term of the size of the hiding term comes in, and the terms of the identity signatures and the KEM go under its root (`Gyre.Party.Quantum`).

The solvers hold private random oracles, which the adversary's queries reach in superposition. Their domain is infinite, so to remove
them costs a PRF that is secure against quantum queries. Their answers also read the solvers' lists of processes, opened batches and
streams, which needs a scan at each query or a memory that can be read in superposition.

At most `f` parties are corrupt, chosen at the start, and `T` is at least `2 f + 1`. The forgery is the ordinary one. No claim says that a
batch ends. `NG` bounds the key generations and `N` the attempts that reach their first opening after the lock, over all keys. The stock
signer in `euf65` shows `t` whole and makes at most `L` passes, for any `L` from 6 on; FIPS 204 allows 814 or more. No bound here is for a
signer that shows `t1` alone. `Statement/Stays` names the solvers as circuits and counts their calls. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Quantum
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The calls of digests and challenges. -/
abbrev hashes : In p π ⊕ Move p π → Bool := fun x => x matches .inl (.hash _) | .inl (.kappa ..) | .inl (.coin _)
/-- Calls of the oracle in one move of a party, and calls of digests and challenges, or of challenges alone, in one move of a reduction. -/
def busy (p : Setup) : ℕ := 8 * (p.N + 2) ^ 2
def chained (p : Setup) (π : Primitives) : ℕ := Late.perMove (kinds p π) 3 + 3 * busy p
def parted (p : Setup) : ℕ := p.N + 1 + 3 * busy p
abbrev sizes (p : Setup) (π : Primitives) := Late.sizes (kinds p π) gyre 3 ((p.N + 1) ^ 2 + 2)
/-- Under each public key the adversary makes at most `a` moves, and its gains in the three games are at most `e₁`, `(x, e₂)` and `e₃`. -/
def Meets (𝒜 : Adversary p π) (a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop := ∀ k, Law.Calls Sum.isRight (𝒜 k) a ∧
  Collide.Resists Sum.isLeft (𝒜 k) 2 (2 * busy p * a) (1 / 2 ^ 512) e₁ ∧ Hide.ResistsBy Sum.isLeft (𝒜 k) 1 0 (1 / 2 ^ 256) x e₂ ∧
  HashChain.Resists Sum.isLeft hashes (𝒜 k) (sizes p π) (chained p π * a) (parted p * a) e₃
/-- The bound on the ideal service, given a bound `b` on the online games. False tags and equal nonces add two terms. -/
def rooted (p : Setup) (a : ℕ) (e₁ x e₂ e₃ b : ℝ) : ℝ :=
  e₁ + p.procs ^ 2 / 2 ^ 512 + (√(b + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) + x) ^ 2
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
/-- The forger of the online game for key generation number `g`. -/
def online (g N : ℕ) (𝒜 : Adversary p π) : Online.Forger (.plain H E) :=
  Late.toOnline (format mat) H E g N (simulator enc mat gyre H E 𝒜)
/-- From the real service to the stock signer, ML-DSA-65's own MLWE instance, the identity signatures and the KEM. The MLWE term comes
`NG N` times. The mean over `ρ` is small for a random ExpandA and is a premise for a fixed one. -/
def Below [Inhabited π.sig.Sig] (𝒜 : Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop :=
  let W := World.plain H E; let B := client enc mat gyre H E NG N 𝒜
  chance p.C False B ≤ ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) +
    ∑ y ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (distinguisher p.C B y.1 y.2) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure +
    rooted p a e₁ x e₂ e₃ (∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (online enc mat H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (online enc mat H E g N 𝒜) τ)) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299))
/-- On the ideal service, down to the online game. -/
def Hides : Prop := ∀ (p : Setup) (π : Primitives) enc mat H E (𝒜 : Adversary p π) (NG N a : ℕ) (e₁ x e₂ e₃ : ℝ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  let W := World.plain H E
  chance p.C True (client enc mat gyre H E NG N 𝒜) ≤
    rooted p a e₁ x e₂ e₃ (∑ g ∈ range NG, W.Pr (Online.game W false (online enc mat H E g N 𝒜))) ∧
  ∀ g, Online.Starts W (online enc mat H E g N 𝒜) N
/-- The whole bound, for each adversary at its own gains. `Witness.counted` gives the gains of a classical adversary. -/
def ByRules : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  Below enc mat H E 𝒜 NG N L a e₁ x e₂ e₃
/-- The game answers a call of the oracle by one value of its table, with no draw and no change of state, so `Quantum.Born` applies. -/
def Tables : Prop := ∀ (p : Setup) (π : Primitives) enc mat Γ H E (keys : Public p.N π),
  Law.Pointwise Sum.isLeft Sum.isRight 1 (answer enc mat Γ H E keys)
/-- The gains of a quantum adversary. A classical call counts as a query or as a call of honest code, whichever gives less. -/
def collisions (p : Setup) (q d h a : ℕ) : ℝ := let n : ℝ := 2 * busy p * a
  min (collisionBound (3 * q + 2 * h) (3 * d + 2 * h) n (1 / 2 ^ 512)) (collisionBound (3 * q) (3 * d) (n + 2 * h) (1 / 2 ^ 512))
def chains (p : Setup) (π : Primitives) (q d h a : ℕ) : ℝ := let n : ℝ := chained p π * a; let m : ℝ := parted p * a
  min (chainBound (sizes p π) (Late.share p) (q + h) (d + h) n m) (chainBound (sizes p π) (Late.share p) q d (n + h) (m + h))
/-- The shadow of a quantum adversary meets the three premises at these gains, so each claim by rules holds for it. -/
def ShadowMeets : Prop := ∀ (p : Setup) (π : Primitives)
  (A : Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Meets A.shadow a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves. -/
def AgainstQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h →
  (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Below enc mat H E A.shadow NG N L a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
/-- At 17 of 25 with 8 corrupt parties and at most `2^21` rows, against `2^96` queries at any depth and `2^64` moves, which give about `2^55`
signatures. Of the three terms of the oracle, hiding of 256-bit keys leads. It enters as `(√b + x)^2` and is void from `d q = 2^254` on. So on
the ideal service the bound `b` on the online games doubles and gains `2^-60`. The terms of the identity signatures and the KEM come on top.
With expanded seeds the two hiding terms are void from `d q = 2^252`, and `Gyre.Party.Lifted.Sized` gives the total. The total adds the terms of the identity signatures, the KEM and
failures, which the primitives set, and `NG N` terms of MLWE inside `b`. It is void, by a search among challenges (an estimate), once `2 NG d q` nears `2^225`. The term for hash chains grows with `f`. At the same
counts it is about `2^-61` at 67 of 100 with 33 corrupt parties, the size of the hiding term. At 86 of 128 with 42 it is at least `2^-36`
for every `h`, `a` and number of rows, so it leads and the gain is about `2^-35` (both computed outside Lean). -/
def Sizes : Prop := ∀ (p : Setup) (π : Primitives) (q d h a : ℕ), p.N = 25 → p.T = 17 → p.f = 8 → p.rows ≤ 2 ^ 21 → p.procs ≤ 2 ^ 64 →
  q ≤ 2 ^ 96 → d ≤ 2 ^ 96 → h ≤ 2 ^ 96 → a ≤ 2 ^ 64 →
  let e₁ := collisions p q d h a; let x := 2 * √((d : ℝ) * q / 2 ^ 256); let e₃ := chains p π q d h a
  (e₁ ≤ 1 / 2 ^ 205 ∧ x ≤ 1 / 2 ^ 31 ∧ e₃ ≤ 1 / 2 ^ 120) ∧ ∀ b, 0 ≤ b → rooted p a e₁ x (h / 2 ^ 256) e₃ b ≤ 2 * b + 1 / 2 ^ 60
end Gyre.Keyed.Typed.Lifted
