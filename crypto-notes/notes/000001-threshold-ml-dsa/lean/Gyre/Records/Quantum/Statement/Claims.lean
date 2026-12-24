import Gyre.Records.Quantum.Statement.Simulator
import Gyre.Records.Statement.Simulator
import Gyre.Records.Statement.TypedGivers
import Common.OracleGames.Statement.Rules
import Quantum.Statement.Looks
import Quantum.Lift.Statement.Lift
/-! # The typed party with many records against quantum queries to cSHAKE256

These are the claims of `Gyre.Keyed.Quantum` for many records and resharing. The oracle enters the bound through three games alone: a collision among
honest calls, hiding of keys, and hash chains. So the bound holds for each adversary at its own gain in these games. A quantum adversary queries
the oracle in superposition and drives the parties by classical moves. It enters as its shadow. The hash `H` of FIPS 204 and ExpandA are fixed
functions. What stays ideal, and the premise on callers that no honest newcomer is handed a share by a committee beyond its bound, are listed in
`Gyre.Records.Statement.Typed`.

The game is the wider one of `Gyre.Records.Statement.TypedGivers`. The adversary wins by a forgery, or when a newcomer reads vectors of honest givers
that lie on no polynomials of the old committee's degree. This adds no term, and the solvers in `linkTerms` run the wider game. The ordinary game is
below it (`Wider`), and `GiversAgree` bounds the new event alone. The event needs `f + 2` gifts under honest names and tests what a newcomer reads, so no claim
here says that the share it takes fits the key.

The solvers hold private random oracles on infinite domains, which the adversary's queries reach in superposition. To remove them costs a PRF that
is secure against quantum queries, and `Gyre.Prf.Records` makes that step in the form of `AgainstQuantum`. Their answers also read the solvers' lists of dealings, opened batches and streams,
which needs a scan at each query or a memory that can be read in superposition. Seeds are drawn uniformly. With seeds of 256 bits that the code expands,
one more term of the size of the hiding term comes in, and the terms of the identity signatures and the KEM go under its root, as `Gyre.Party.Quantum`
shows for one record.

Corruption is static and the forgery is the ordinary one. No claim says that a batch ends. `p.T` and `p.f` cap the sizes and bounds of all committees,
and a corrupt member at place `k` of a record needs `k` corrupt parties below it. `NG` bounds the key generations and `N` the attempts that reach their first
opening after the lock, over all keys. These claims are for short masks, and `Gyre.Band.Records.Quantum` has wide ones. The stock signer in `euf65` shows `t`
whole and makes at most `L` passes, for any `L` from 6 on; FIPS 204 allows 814 or more. For short masks, only `Gyre.Prf.Records` goes on to `t₁` alone.
Keys and signatures are values, and no claim here reaches the bytes of FIPS 204. The hiding term is void from `d q = 2^254` on, and the bound once the number of links times `d q` nears `2^256` or, by a search among challenges, `2 NG d q` nears `2^225` (estimates).
`Statement/Prices` gives numbers, and `Statement/Stays` names the solvers as circuits and counts their calls. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The calls of digests and challenges. -/
abbrev hashes : In p π ⊕ Move p π → Bool := fun x => x matches .inl (.hash _) | .inl (.kappa ..) | .inl (.coin _)
/-- Calls of the oracle in one move of a party, and calls of digests and challenges, or of challenges alone, in one move of a reduction. -/
def busy (p : Setup) : ℕ := 16 * (p.N + 2) ^ 2
def chained (p : Setup) (π : Primitives) : ℕ := Late.perMove (kinds p π) 7 + 3 * busy p
def parted (p : Setup) : ℕ := p.N + 1 + 3 * busy p
abbrev sizes (p : Setup) (π : Primitives) := Late.sizes (kinds p π) gyre 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4)
/-- Under each public key the adversary makes at most `a` moves, and its gains in the three games are at most `e₁`, `(x, e₂)` and `e₃`. -/
def Meets (𝒜 : Adversary p π) (a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop := ∀ k, Law.Calls Sum.isRight (𝒜 k) a ∧
  Collide.Resists Sum.isLeft (𝒜 k) 2 (2 * busy p * a) (1 / 2 ^ 512) e₁ ∧ Hide.ResistsBy Sum.isLeft (𝒜 k) 1 0 (1 / 2 ^ 256) x e₂ ∧
  HashChain.Resists Sum.isLeft hashes (𝒜 k) (sizes p π) (chained p π * a) (parted p * a) e₃
/-- The chance that ciphertexts to two fresh link keys are equal. -/
def cross (π : Primitives) : ℝ := Env.closed.Pr do
  let a ← π.kem.keygen; let b ← π.kem.keygen
  let c ← π.kem.encaps a.1; let d ← π.kem.encaps b.1
  pure (c.1 = d.1)
/-- The number of links. -/
def linked (π : Primitives) : ℕ := 2 * π.seats * π.slots
/-- The bound on the ideal service, given a bound `b` on the online games. Equal nonces, link keys and ciphertexts, false tags, and keys that meet a
hidden key with no query add terms. An honest read at the place of a corrupt dealer meets a drawn key by chance alone; for a derived key, up to `2^8` keys
share a value, hence `2^248`. -/
def rooted (p : Setup) (π : Primitives) (a : ℕ) (e₁ x e₂ e₃ b : ℝ) : ℝ :=
  e₁ + p.procs ^ 2 / 2 ^ 512 + π.slots ^ 2 * π.clash + linked π ^ 2 * cross π + busy p * a / 2 ^ 248 +
    (√(b + e₃ + (3 * p.N * a + linked π * π.slots) / 2 ^ 256 + e₂) + x) ^ 2
/-- The caps on sizes, and a code that is one to one. -/
def Fair (p : Setup) (π : Primitives) (enc : Use × Digest → Bytes) : Prop :=
  p.N ≤ 2 ^ 20 ∧ p.rows ≤ 2 ^ 24 ∧ p.T ≤ π.seats ∧ enc.Injective
variable [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
/-- The forger of the online game for key generation number `g`. It draws the seeds of the service. -/
def online (g N : ℕ) (𝒜 : Adversary p π) : Online.Forger (.plain H E) := fun pk => do
  let z ← closed (seeds π)
  Late.toOnline (format mat z.public) H E g N (simulator z enc mat gyre H E 𝒜) pk
/-- From the real service to the stock signer, ML-DSA-65's own MLWE instance, the identity signatures and the KEM. The MLWE term comes
`NG N` times. The mean over `ρ` is small for a random ExpandA and is a premise for a fixed one. -/
def Below [Inhabited π.sig.Sig] (𝒜 : Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop :=
  let W := World.plain H E; let B := Givers.client enc mat gyre H E NG N 𝒜
  chance p.C False B ≤ linkTerms B +
    rooted p π a e₁ x e₂ e₃ (∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (online enc mat H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (online enc mat H E g N 𝒜) τ)) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299))
/-- On the ideal service, down to the online game. -/
def Hides : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat H E (𝒜 : Adversary p π) (NG N a : ℕ) (e₁ x e₂ e₃ : ℝ),
  Fair p π enc → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  let W := World.plain H E
  chance p.C True (Givers.client enc mat gyre H E NG N 𝒜) ≤
    rooted p π a e₁ x e₂ e₃ (∑ g ∈ range NG, W.Pr (Online.game W false (online enc mat H E g N 𝒜))) ∧
  ∀ g, Online.Starts W (online enc mat H E g N 𝒜) N
/-- The whole bound, for each adversary at its own gains. -/
def ByRules : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ),
  Fair p π enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  Below enc mat H E 𝒜 NG N L a e₁ x e₂ e₃
/-- The game, with the mark or without, answers a call of the oracle by one value of its table, with no draw and no change of state, so `Quantum.Born` applies. -/
def Tables : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat Γ H E (keys : Public p.N π),
  Law.Pointwise Sum.isLeft Sum.isRight 1 (Givers.marked enc mat Γ H E keys) ∧ Law.Pointwise Sum.isLeft Sum.isRight 1 (answer enc mat Γ H E keys)
/-- On either service, the ordinary game is won no more often than the wider one, so each bound holds for it. -/
def Wider : Prop := Givers.Wider gyre
/-- The mark alone, with no term for ML-DSA-65, its MLWE instance or ExpandA. The solvers run the wider game with both caps at 0. -/
def GiversAgree (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π) (a : ℕ)
  (e₁ x e₂ e₃ : ℝ), Fair p π enc → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  chance p.C False (Givers.flagged enc mat Γ H E 𝒜) ≤ linkTerms (Givers.client enc mat Γ H E 0 0 𝒜) + rooted p π a e₁ x e₂ e₃ 0
/-- The gains of a quantum adversary. A classical call counts as a query or as a call of honest code, whichever gives less. -/
def collisions (p : Setup) (q d h a : ℕ) : ℝ := let n : ℝ := 2 * busy p * a
  min (collisionBound (3 * q + 2 * h) (3 * d + 2 * h) n (1 / 2 ^ 512)) (collisionBound (3 * q) (3 * d) (n + 2 * h) (1 / 2 ^ 512))
def chains (p : Setup) (π : Primitives) (q d h a : ℕ) : ℝ := let n : ℝ := chained p π * a; let m : ℝ := parted p * a
  min (chainBound (sizes p π) (Late.share p) (q + h) (d + h) n m) (chainBound (sizes p π) (Late.share p) q d (n + h) (m + h))
/-- The shadow of a quantum adversary meets the three premises at these gains, so each claim by rules holds for it. -/
def ShadowMeets : Prop := ∀ (p : Setup) (π : Primitives)
  (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Meets A.shadow a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves. -/
def AgainstQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  Fair p π enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h →
  (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Below enc mat H E A.shadow NG N L a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
end Gyre.Records.Typed.Lifted
