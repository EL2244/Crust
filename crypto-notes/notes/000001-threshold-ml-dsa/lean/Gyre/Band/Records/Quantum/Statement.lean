import Gyre.Records.Quantum.Statement.Stays
import Gyre.Records.Quantum.Statement.Prices
import Gyre.Band.Reshare.Statement
import Gyre.Band.Engine.QuantumStock
import Common.LowBits.Statement
/-! # Wide masks on the typed party with many records, against quantum queries to cSHAKE256

The parties of `Gyre.Records.Statement.Typed` run the circuit with wide masks. No lattice problem appears beside the unforgeability of ML-DSA-65, the
identity signatures and the KEM. What stays ideal and the premise on callers are in `Typed`: no honest newcomer is handed a share by a committee
beyond its bound. The game is the wider one of `Gyre.Records.Statement.TypedGivers`, which is also won when a newcomer reads vectors of honest givers
that disagree. The ordinary game is below it (`Wider`), and `Main.lean` also proves `Gyre.Records.Typed.Lifted.GiversAgree` for wide masks, the bound
on the new event alone. No claim says that the share a newcomer takes fits the key. All parties use wide masks by assumption: no job, digest or share records the form of the masks, so mixed records are
outside. The premises on the oracle, their terms and their limits are those of `Gyre.Records.Quantum.Statement.Claims`, since the two circuits
prepare in the same number of rounds. So the numbers of `Gyre.Records.Quantum.Statement.Prices` for `rooted` and for large committees hold here too.

`euf65` is the signer on ideal draws of its key and nonces, with all of `t` shown (`true`) or `t₁` alone (`false`). The mean over `ρ` is a term of the
bound and no named problem. It is small for a random ExpandA (`UniformExpand`), 1 for some functions, and an assumption for a fixed one. The solvers are
circuits around the adversary's own. They keep private random oracles, with the limits that `Gyre.Records.Quantum.Statement.Stays` lists, and
`Gyre.Prf.Records` puts a PRF in their place in the form of `AgainstQuantum` and `JoinsHigh`. The draws at the start cover all processes and link keys. Keys and
signatures are values, and no claim here reaches the bytes of FIPS 204.
`Gyre.Records.Typed.Witness.signs` runs a key generation, a resharing and a signing job with wide masks on these parties. -/
noncomputable section
namespace Gyre.Band.Records.Lifted
open Common Classical Finset Gyre.Records Gyre.Records.Typed Gyre.Records.Typed.Lifted Quantum
open Gyre.Engine (Setup AtMost privately probes)
open Gyre.Keyed (Key Nil closed Digest Long)
open Gyre.Keyed.Typed.Lifted (circuit Stays Plainly played)
open Gyre.Band.Engine (band openings)
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK]
  (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

/-- The forger of the game of `Gyre.Band` for key generation number `g`: it draws the seeds and runs the simulator inside the late game. -/
def banded (g N : ℕ) (𝒜 : Typed.Adversary p π) : Forger (.plain H E) := fun pk => do
  let z ← closed (seeds π)
  (·.2.1.2) <$> Records.Late.play (format mat z.public) band H E (Records.Late.planted band H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) ([], 0) (Lifted.simulator z enc mat band H E 𝒜)
/-- From the real service to the stock signer, the identity signatures and the KEM. -/
def Below [Inhabited π.sig.Sig] (𝒜 : Typed.Adversary p π) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop :=
  let W := World.plain H E; let B := Typed.Givers.client enc mat band H E NG N 𝒜
  chance p.C False B ≤ linkTerms B + rooted p π a e₁ x e₂ e₃ (∑ g ∈ range NG, W.euf65 true L (toStock W L (banded enc mat H E g N 𝒜)) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299))
/-- For each adversary, at its own gains in the three games on the oracle. Each forger asks for at most `N` attempts. -/
def ByRules : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π) (NG N L a : ℕ)
  (e₁ x e₂ e₃ : ℝ), Lifted.Fair p π enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ → Meets 𝒜 a e₁ x e₂ e₃ →
  Below enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ ∧ ∀ g, Starts (.plain H E) (banded enc mat H E g N 𝒜) N
/-- On either service, the ordinary game is won no more often than the wider one, so each bound holds for it. -/
def Wider : Prop := Typed.Givers.Wider band
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves. -/
def AgainstQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  Lifted.Fair p π enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  Below enc mat H E A.shadow NG N L a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Lifted.chains p π q d h a)
/-- The same against the game with `t₁` alone. It adds under the root, for each key generation, the share of atypical keys (a premise for fixed
functions), the cone and a guess of a probed message. Its forger asks for at most `N + n` signatures. The cone is small from about
`n = 2^38` probes on, and the forger then solves a linear program, whose work no claim counts. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π)
  (NG N L a n : ℕ) pre (R : LowBits.Solver) (e₁ x e₂ e₃ : ℝ), Lifted.Fair p π enc → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ →
  Meets 𝒜 a e₁ x e₂ e₃ → let W := World.plain H E; let B := Typed.Givers.client enc mat band H E NG N 𝒜
  chance p.C False B ≤ linkTerms B + rooted p π a e₁ x e₂ e₃
    (∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (toStock W L (banded enc mat H E g N 𝒜))) +
      NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)) ∧
  ∀ g pk, (LowBits.reduce W pre R n (toStock W L (banded enc mat H E g N 𝒜)) pk).Calls Sum.isRight (N + n)
/-- The mean over any finite space of functions in place of ExpandA, each of whose values is uniform. The hash, the primitives and the
adversary may depend on the function. The root is opened at the cost of a factor 2, so the terms with no solver count at most twice. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).kem.EK] [∀ ω, Inhabited (π ω).sig.Sig] enc (mat : Ω → _) (H : Ω → Bytes → Out)
  (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N L a : ℕ) (e₁ x e₂ e₃ : ℝ), (∀ ω, Lifted.Fair p (π ω) enc) → 6 ≤ L → 0 ≤ e₁ → 0 ≤ x → 0 ≤ e₂ → 0 ≤ e₃ →
  (∀ ω, Meets (𝒜 ω) a e₁ x e₂ e₃) → let B ω := Typed.Givers.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  (𝔼 ω, chance p.C False (B ω)) ≤ (𝔼 ω, (linkTerms (B ω) + 2 * rooted p (π ω) a e₁ x e₂ e₃ 0 +
      2 * ∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (toStock _ L (banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω))))) +
    2 * NG * (N / 2 ^ 199 + N / 2 ^ 299)
/-- The whole bound at the sizes of `Corner`. Let each solver have advantage at most `s` on an identity key, `c` on the KEM and `e` on the stock signer,
and let `μ` bound the mean over `ρ`. The terms `s` and `c` come as with short masks, `e` and `μ` come `2 NG` times, and no term on MLWE appears. -/
def Total : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ) (s c e μ : ℝ),
  Corner p π q d h a → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let B := Typed.Givers.client enc mat band H E NG N A.shadow
  0 ≤ s → 0 ≤ c → 0 ≤ e → 0 ≤ μ → (∀ i, π.sig.euf Env.closed (forger p.C B i) ≤ s) → (∀ t b, π.kem.cca Env.closed (distinguisher p.C B t b) ≤ c) →
  (∀ g, W.euf65 true L (toStock W L (banded enc mat H E g N A.shadow)) ≤ e) →
  (𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) ≤ μ →
  chance p.C False B ≤ 2 ^ 10 * s + 50 * 2 ^ 30 * (c + π.failure) + 2 * NG * (e + μ + N / 2 ^ 299) + 1 / 2 ^ 60

/-! ## The solvers -/
/-- The layers of `Gyre.Records.Quantum.Statement.Stays`, with wide masks. -/
def simLayer : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig) :=
  ⟨Seeds p.N π × Lifted.Mem p π, Side p π, Side.Out, Side.law, fun z => pure (z.public, z, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Lifted.respond s.1 enc mat band H E x s.2, fun a _ => pure a⟩
def lateLayer (g N : ℕ) : Layer (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) :=
  ⟨(Online.Key × Public p.N π × Records.Late.Draws (kinds p π)) × Records.Late.State (kinds p π) × Records.Late.Script (kinds p π) × ℕ, Records.Late.In (kinds p π),
    Records.Late.In.Out, Records.Late.In.law,
    fun pk => closed (seeds π) >>= fun z => (fun ω => (z, (pk, z.public, ω), ⟨[], [], [], [], [], []⟩, [], 0)) <$> sample (unif (Records.Late.Draws (kinds p π))),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Records.Late.answer (format mat s.1.2.1) band H E (Records.Late.planted band H E g N s.1.1.1.1 s.1.1.2 fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) s.1.2.2 x s.2,
    fun a _ => pure a.2⟩
def bandLayer (g N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) :=
  let L := (simLayer enc mat H E).comp (lateLayer mat H E g N)
  ⟨L.σ, Both p π ⊕ Column p, Wide.Out, fun | .inl y => L.ν y | .inr _ => unif Long,
    fun pk => gathered (L.first pk), fun x s => gathered (L.host x s), fun a s => gathered (L.last a s)⟩
def clientLayer (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × Typed.State p π × Prop, Typed.In p π, Typed.In.Out, Typed.In.law, fun k => pure (k, k, ⟨[], [], [], [], []⟩, False),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Typed.Givers.marked enc mat band H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- The forger of the game with wide masks and the parties over the service stay quantum, with 5 values and 1 value of private oracles for
each query. The three solvers are code around them. -/
def StaysQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (NG N L : ℕ),
  (∀ g, Stays Sum.isLeft (banded enc mat H E g N) (bandLayer (p := p) (π := π) enc mat H E g N) 5 (spent p)) ∧
  Stays Sum.isLeft (Typed.Givers.client enc mat band H E NG N) (clientLayer (p := p) (π := π) enc mat H E NG N) 1 (busy p) ∧
  Plainly (toStock (.plain H E) L) ∧ (∀ i, Plainly fun B : Client p.N π => forger p.C B i) ∧
  ∀ i l, Plainly fun B : Client p.N π => distinguisher p.C B i l
/-- Against `a` moves, each forger of the stock signer asks for at most `N` signatures. A forger of identity signatures asks for at most
`(p.T + 1) a`, and a distinguisher for at most `p.T a` decapsulations. -/
def Asks : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Typed.Adversary p π) (NG N L a : ℕ),
  (∀ k, Law.Calls Sum.isRight (𝒜 k) a) → let B := Typed.Givers.client enc mat band H E NG N 𝒜
  (∀ g pk, (toStock (.plain H E) L (banded enc mat H E g N 𝒜) pk).Calls Sum.isRight N) ∧
  (∀ i vk, Law.Calls Sum.isRight (forger p.C B i vk) ((p.T + 1) * a)) ∧
  ∀ i l x, Law.Calls Sum.isRight (distinguisher p.C B i l x) (p.T * a)
/-- Each term of `Below` for a quantum adversary is the advantage of a circuit that keeps its queries and layers, with private values
and signing or decapsulation queries counted. -/
def Joins : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := spent p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := bandLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  let B := Typed.Givers.client enc mat band H E NG N A.shadow; let S := Band.Engine.stockLayer H E L pure
  (∀ g, W.euf65 true L (toStock W L (banded enc mat H E g N A.shadow)) = W.euf65 true L (played (β' := Bytes × Sig) A (on g) S n) ∧
    (circuit A (on g) S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (on g) S n k) N) ∧
  (∀ i, π.sig.euf Env.closed (forger p.C B i) = π.sig.euf Env.closed (played A cl (forgerLayer i) m) ∧
    (circuit A cl (forgerLayer i) m).Caps (privately _ _) 1 q d m ∧ ∀ k, AtMost Sum.isRight (played A cl (forgerLayer i) m k) ((p.T + 1) * a)) ∧
  ∀ i l, π.kem.cca Env.closed (distinguisher p.C B i l) = π.kem.cca Env.closed (played A cl (distinguisherLayer i l) m) ∧
    (circuit A cl (distinguisherLayer i l) m).Caps (privately _ _) 1 q d m ∧
    ∀ x, AtMost Sum.isRight (played A cl (distinguisherLayer i l) m x) (p.T * a)
/-- The bound for a quantum adversary against the game with `t₁` alone, with its circuit, which asks for at most `N + r` signatures.
The cone needs about `r = 2^38` probes, and the caps on the circuit leave out the work of the linear program. -/
def JoinsHigh : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h r : ℕ) pre (R : LowBits.Solver),
  Lifted.Fair p π enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := spent p * (a + 2) + 5 * h
  let on g := bandLayer (p := p) (π := π) enc mat H E g N
  let B := Typed.Givers.client enc mat band H E NG N A.shadow; let S := Band.Engine.stockLayer H E L (probes H E pre R r)
  chance p.C False B ≤ linkTerms B + rooted p π a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Lifted.chains p π q d h a)
    (∑ g ∈ range NG, W.euf65 false L (played (β' := Bytes × Sig) A (on g) S n) +
      NG * (LowBits.atypical W pre Stock.key L + LowBits.cone r + r / 2 ^ 512) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)) ∧
  ∀ g, (circuit A (on g) S n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (on g) S n k) (N + r)
end Gyre.Band.Records.Lifted
