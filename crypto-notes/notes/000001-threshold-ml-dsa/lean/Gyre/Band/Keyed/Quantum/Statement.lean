import Gyre.Keyed.Quantum.Statement.Stays
import Gyre.Band.Keyed.Statement
import Gyre.Band.Engine.QuantumStock
/-! # Wide masks on the typed party, against quantum queries to cSHAKE256

The parties of `Gyre.Keyed.Statement.Typed` run the circuit with wide masks. No lattice problem appears beside the unforgeability of
ML-DSA-65, the identity signatures and the KEM. The limits that belong to wide masks are those in the header of `Gyre.Band.Keyed.Statement`.
The premises on the oracle and their terms are those of `Gyre.Keyed.Quantum.Statement.Claims`, since the two circuits prepare in the same
number of rounds. The numbers given there hold at 17 of 25. The term for hash chains grows with the committee and with `f`, whatever the
number of corrupt parties. By a computation outside Lean, for the same counts, it leads from 92 parties on at the largest `f`, it is near
`2^-36` at 86 of 128 and `2^-25.7` at 127 of 128 with `f = 63`, and at 86 of 128 it is void from `q = d = 2^114` on.

`euf65` is the signer on ideal draws of its key and nonces, with all of `t` shown (`true`) or `t₁` alone (`false`). The mean over `ρ` is a
term of the bound and no named problem. It is small for a random ExpandA (`UniformExpand`), 1 for some functions, and an assumption for a
fixed one. The solvers are circuits around the adversary's own, and they keep private random oracles, with the limits that
`Gyre.Keyed.Quantum.Statement.Stays` lists, and `Gyre.Prf.Links` puts a PRF in their place, at `NG` terms under the root and 2
outside, with `t` shown (`Gyre.Prf.Words` also with `t₁` alone). A private value may be `2 ^ 25` field elements. The draws at the start cover all processes, so a solver that runs makes them as
they are read, which no claim states. No witness runs a signing job with wide masks on these parties. `Gyre.Party.Quantum` carries the bound to the party on bytes. -/
noncomputable section
namespace Gyre.Band.Keyed.Lifted
open Common Classical Finset Gyre.Engine Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted Gyre.Band.Engine Quantum
open scoped BigOperators
variable {p : Setup} {π : Primitives} (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

/-- The forger of the game of `Gyre.Band` for key generation number `g`: the simulator inside the late game. -/
def banded (g N : ℕ) (𝒜 : Typed.Adversary p π) : Forger (.plain H E) := fun pk =>
  (·.2.1.2) <$> Late.play (format mat) band H E (Late.planted band H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) ([], 0) (Lifted.simulator enc mat band H E 𝒜)
/-- From the real service to the stock signer, the identity signatures and the KEM. -/
def Below [Inhabited π.sig.Sig] (𝒜 : Typed.Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop :=
  let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  chance p.C False B ≤ primitives p B + rooted p a e₁ x e₂ e₃ (∑ g ∈ range NG, W.euf65 true L (toStock W L (banded enc mat H E g N 𝒜)) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299))
/-- For each adversary, at its own gains in the three games on the oracle. Each forger asks for at most `N` attempts. -/
def ByRules : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  Below enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ ∧ ∀ g, Starts (.plain H E) (banded enc mat H E g N 𝒜) N
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves. -/
def AgainstQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (Two Typed.In.Out fun _ => Typed.Sent p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h →
  (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Below enc mat H E A.shadow NG N L a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Typed.Lifted.chains p π q d h a)
/-- The same against the game with `t₁` alone, with the terms of `Gyre.Band.Keyed.FromHighBits` under the root. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π) (NG N L a n : ℕ) pre
  (R : LowBits.Solver) (e₁ x e₂ e₃ : ℝ), p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ →
  Meets 𝒜 a e₁ x e₂ e₃ → let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  chance p.C False B ≤ primitives p B + rooted p a e₁ x e₂ e₃
    (∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (toStock W L (banded enc mat H E g N 𝒜))) +
      NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)) ∧
  ∀ g pk, (LowBits.reduce W pre R n (toStock W L (banded enc mat H E g N 𝒜)) pk).Calls Sum.isRight (N + n)
/-- The mean over any finite space of functions in place of ExpandA, each of whose values is uniform. The hash, the
primitives and the adversary may depend on the function. The root is opened at the cost of a factor 2. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).sig.Sig] enc (mat : Ω → _) (H : Ω → Bytes → Out) (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N L a : ℕ)
  (e₁ x e₂ e₃ : ℝ), p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ →
  (∀ ω, Meets (𝒜 ω) a e₁ x e₂ e₃) → let B ω := Typed.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  (𝔼 ω, chance p.C False (B ω)) ≤ (𝔼 ω, (primitives p (B ω) +
      2 * ∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (toStock _ L (banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω))))) +
    e₁ + p.procs ^ 2 / 2 ^ 512 + 2 * (NG * (N / 2 ^ 199 + N / 2 ^ 299) + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) + 2 * x ^ 2

/-! ## The solvers -/
/-- The layers of `Gyre.Keyed.Quantum.Statement.Stays`, with wide masks. -/
def simLayer : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) Unit (RL (kinds p π)) (Digest × Bytes × Sig) :=
  ⟨Seeds p.N π × Lifted.Mem p π, Side p π, Side.Out, Side.law, fun _ => closed (seeds π) >>= fun z => pure (z.public, z, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Lifted.respond s.1 enc mat band H E x s.2, fun a _ => pure a⟩
def lateLayer {κ : Late.Kinds p} (F : Late.Format κ) (g N : ℕ) : Layer Unit (RL κ) (κ.Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) :=
  ⟨(Online.Key × Late.Draws κ) × Late.State κ × Late.Script κ × ℕ, Late.In κ, Late.In.Out, Late.In.law,
    fun pk => (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, [], 0)) <$> sample (unif (Late.Draws κ)),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Late.answer F band H E (Late.planted band H E g N s.1.1.1.1 s.1.1.2 fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) s.1.2 x s.2,
    fun a _ => pure a.2⟩
def bandLayer (g N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) :=
  let L := (simLayer enc mat H E).comp (lateLayer H E (format mat) g N)
  ⟨L.σ, Both p π ⊕ Column p, Wide.Out, fun | .inl y => L.ν y | .inr _ => unif Long,
    fun pk => gathered (L.first pk), fun x s => gathered (L.host x s), fun a s => gathered (L.last a s)⟩
def clientLayer (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × Typed.State p π, Typed.In p π, Typed.In.Out, Typed.In.law, fun k => pure (k, k, ⟨∅, none, [], [], [], [], false⟩),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Typed.answer enc mat band H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- The forger of the game with wide masks and the parties over the service stay quantum, with 5 values and 1 value of private oracles for
each query. The three solvers are code around them. -/
def StaysQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (NG N L : ℕ),
  (∀ g, Lifted.Stays Sum.isLeft (banded enc mat H E g N) (bandLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p)) ∧
  Lifted.Stays Sum.isLeft (Typed.client enc mat band H E NG N) (clientLayer (p := p) (π := π) enc mat H E NG N) 1 (busy p) ∧
  Plainly (toStock (.plain H E) L) ∧ (∀ i, Plainly fun B : Client p.N π => forger p.C B i) ∧
  ∀ i l, Plainly fun B : Client p.N π => distinguisher p.C B i l
/-- Against `a` moves, each forger of the stock signer asks for at most `N` signatures. A forger of identity signatures asks for at most
`(n + 1) a` among `n` parties, and a distinguisher for at most `n a` decapsulations. -/
def Asks : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π) (NG N L a : ℕ),
  (∀ k, Law.Calls Sum.isRight (𝒜 k) a) → let B := Typed.client enc mat band H E NG N 𝒜
  (∀ g pk, (toStock (.plain H E) L (banded enc mat H E g N 𝒜) pk).Calls Sum.isRight N) ∧
  (∀ i vk, Law.Calls Sum.isRight (forger p.C B i vk) ((p.N + 1) * a)) ∧
  ∀ i l x, Law.Calls Sum.isRight (distinguisher p.C B i l x) (p.N * a)
/-- Each term of `Below` for a quantum adversary is the advantage of a circuit that keeps its queries and layers, with private values
and signing or decapsulation queries counted. -/
def Joins : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := bandLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  let B := Typed.client enc mat band H E NG N A.shadow; let S := Band.Engine.stockLayer H E L pure
  (∀ g, W.euf65 true L (toStock W L (banded enc mat H E g N A.shadow)) = W.euf65 true L (Lifted.played (β' := Bytes × Sig) A (on g) S n) ∧
    (Lifted.circuit A (on g) S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (Lifted.played (β' := Bytes × Sig) A (on g) S n k) N) ∧
  (∀ i, π.sig.euf Env.closed (forger p.C B i) = π.sig.euf Env.closed (Lifted.played A cl (forgerLayer i) m) ∧
    (Lifted.circuit A cl (forgerLayer i) m).Caps (privately _ _) 1 q d m ∧ ∀ k, AtMost Sum.isRight (Lifted.played A cl (forgerLayer i) m k) ((p.N + 1) * a)) ∧
  ∀ i l, π.kem.cca Env.closed (distinguisher p.C B i l) = π.kem.cca Env.closed (Lifted.played A cl (distinguisherLayer i l) m) ∧
    (Lifted.circuit A cl (distinguisherLayer i l) m).Caps (privately _ _) 1 q d m ∧
    ∀ x, AtMost Sum.isRight (Lifted.played A cl (distinguisherLayer i l) m x) (p.N * a)
/-- The bound for a quantum adversary against the game with `t₁` alone, with its circuit, which asks for at most `N + r` signatures. -/
def JoinsHigh : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h r : ℕ) pre (R : LowBits.Solver),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L →
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h
  let on g := bandLayer (p := p) (π := π) enc mat H E g N
  let B := Typed.client enc mat band H E NG N A.shadow; let S := Band.Engine.stockLayer H E L (probes H E pre R r)
  chance p.C False B ≤ primitives p B + rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Typed.Lifted.chains p π q d h a)
    (∑ g ∈ range NG, W.euf65 false L (Lifted.played (β' := Bytes × Sig) A (on g) S n) +
      NG * (LowBits.atypical W pre Stock.key L + LowBits.cone r + r / 2 ^ 512) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)) ∧
  ∀ g, (Lifted.circuit A (on g) S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (Lifted.played (β' := Bytes × Sig) A (on g) S n k) (N + r)
end Gyre.Band.Keyed.Lifted
