import Gyre.Keyed.Statement.Reader
import Gyre.Band.Engine.Statement
import Common.LowBits.Statement
/-! # Wide masks on the party with typed inputs: down to the stock signer

The parties of `Gyre.Keyed.Statement.Typed` run the circuit with wide masks. No lattice problem appears beside the
unforgeability of ML-DSA-65, the identity signatures and the KEM. Read `Typed` for the game, `Reader` for the extractor, and
`Gyre.Keyed.Statement.Simulator` for the simulator and the terms `guesses`.

Scope. A fixed set of at most `f` parties is corrupt, with `2 f < T` and `p.N ≤ 128` parties (`p.Ok`). There is one record, with key generation and
signing. All parties use wide masks by assumption: no job, digest or share records the form of the masks, so mixed records are
outside, and Gyre/Party/Statement/Wide.lean joins the party on bytes. A message is excused once `T - |C|` honest
parties have approved it, in any batch. Progress, robust openings and the strong form are not claimed.

Model. cSHAKE256 is a random oracle, independent of `H`, ExpandA and the primitives, with classical calls; the terms in `Q` are its price. The
parties' seeds and nonces are fresh draws. `euf65` is the signer on ideal draws of its key and nonces, with all of `t` shown (`true`) or `t₁`
alone (`false`); no claim here reaches the bytes of FIPS 204. The signature scheme and the KEM are parameters; the specification takes
ML-DSA-87 and ML-KEM-1024, whose failure rate is `2^-174.8`. The mean over `ρ` is a term of the bound. It is small for a random ExpandA
(`UniformExpand`), void for some functions, and an assumption for a fixed one such as SHAKE128. No claim counts time: as written, the
reductions draw `2 ^ 25` values for each call of a stream and search their logs for each call.
The step to `t₁` alone asks for `n` more signatures, about `2 ^ 38` since the cone is void below that, and solves the linear programs of
`Common.LowBits` for each key generation. `enc₀` encodes the signed texts of the
game with ideal digests, which lies between the parties and the engine; any efficient one-to-one encoding serves.

Names. `NG` bounds the key generations and `N` the signing attempts of a win, `Q` the calls of the oracle and `a` the moves, `L` the
signer's loop and `n` the probes. The witnesses of `Gyre.Keyed` store a key and win the game, but none runs a signing job, the one
part in which wide masks differ. -/
noncomputable section
namespace Gyre.Band.Keyed
open Common Classical Gyre.Engine Gyre.Keyed Gyre.Band.Engine
open Finset hiding image
open scoped BigOperators

/-- The premises on the setup, the encodings and the counts. -/
def Fair (p : Setup) {π : Primitives} (enc : Typed.Use × Digest → Bytes) (enc₀ : Gyre.Keyed.Text p π.bare → Bytes)
    (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Typed.Adversary p π) (Q a : ℕ) : Prop :=
  p.Ok ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Function.Injective enc ∧ Function.Injective enc₀ ∧ Typed.Counted enc mat band H E 𝒜 Q a ∧
    Q ≤ 2 ^ 250 ∧ a ≤ 2 ^ 250
/-- The terms for the identity keys, the links and failures of the KEM. -/
def primitives (p : Setup) {π : Primitives} [Inhabited π.sig.Sig] (B : Client p.N π) : ℝ :=
  ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (distinguisher p.C B x.1 x.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure
/-- The terms for the oracle. -/
def oracle (p : Setup) (Q a : ℕ) : ℝ := let Q' := (p.N + 1) * (Q + 3 * a); let a' := (p.N + 3) * a
  (Q' + 2 * p.N * a') * luck p + guesses p Q' a' + Typed.clashes p Q
/-- One term for the stock signer for each key generation, whose forger asks for at most `N` signatures. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] enc
  (enc₀ : Gyre.Keyed.Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L : ℕ), Fair p enc enc₀ mat H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (Typed.extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + primitives p B + oracle p Q a ∧
  ∀ g pk, (toStock W L (toBand H E g N S) pk).Calls Sum.isRight N
/-- The same against the game with `t₁` alone. It adds, for each key generation, the share of atypical keys (a premise for fixed
functions), the cone and a guess of a probed message. Its forger asks for at most `N + n` signatures. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] enc
  (enc₀ : Gyre.Keyed.Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L n : ℕ) pre (R : LowBits.Solver),
  Fair p enc enc₀ mat H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (Typed.extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (toStock W L (toBand H E g N S))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + primitives p B + oracle p Q a ∧
  ∀ g pk, (LowBits.reduce W pre R n (toStock W L (toBand H E g N S)) pk).Calls Sum.isRight (N + n)
/-- The mean over any finite space of functions in place of ExpandA, each of whose values is uniform. The hash, the primitives and
the adversary may depend on the function. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).kem.CT] [∀ ω, Inhabited (π ω).sig.Sig] enc
  (enc₀ : ∀ ω, Gyre.Keyed.Text p (π ω).bare → Bytes) (mat : Ω → _) (H : Ω → Bytes → Out) (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N Q a L : ℕ),
  (∀ ω, Fair p enc (enc₀ ω) (mat ω) (H ω) (E ω) (𝒜 ω) Q a) → 6 ≤ L →
  let B ω := Typed.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  let S ω := simulator (enc₀ ω) band (H ω) (E ω) (Typed.extractor enc (mat ω) band (H ω) (E ω) (𝒜 ω))
  (𝔼 ω, chance p.C False (B ω)) ≤
    (𝔼 ω, (∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (toStock _ L (toBand (H ω) (E ω) g N (S ω))) + primitives p (B ω))) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299) + oracle p Q a
end Gyre.Band.Keyed
