import Gyre.Links.Statement.Extractor
import Gyre.Band.Engine.Statement
/-! # Wide masks on real links: from parties with digests, keys, tags and signatures to the stock signer

The parties of `Gyre.Links.Statement.Hashed` run the circuit with wide masks. No lattice problem appears beside the
unforgeability of ML-DSA-65, the identity signatures and the KEM.

The scope and the limits are those of `Gyre.Links`: a fixed set of at most `f` corrupt parties, one record, key generation and signing,
seeds and nonces as fresh draws, classical calls of the oracle, and the stock game that shows all of `t`. The signature scheme and the
KEM are parameters; the specification takes ML-DSA-87 and ML-KEM-1024, whose failure rate is `2^-174.8`. The mean over `ρ` is a term
of the bound. It is small for a random ExpandA (`UniformExpand`), void for some functions, and an assumption for a fixed one such as
SHAKE128. `enc₀` encodes the signed texts of the game with ideal digests, which lies between the parties and the engine. -/
noncomputable section
namespace Gyre.Band.Links
open Common Classical Finset Gyre.Engine Gyre.Links Gyre.Band.Engine
open scoped BigOperators

/-- One term for the stock signer for each key generation, one for each honest identity key and each honest link, and statistical terms. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (enc : Hashed.Text p π → Bytes)
  (enc₀ : Gyre.Links.Text p π.bare → Bytes) H E (𝒜 : Hashed.Adversary p π) (NG N Q a L : ℕ), p.Ok → Function.Injective enc →
  Function.Injective enc₀ → Hashed.Counted enc band H E 𝒜 Q a → Q ≤ 2 ^ 250 → a ≤ 2 ^ 250 → 6 ≤ L →
  let W := World.plain H E; let B := Hashed.client enc band H E NG N 𝒜; let S := simulator enc₀ band H E (Hashed.extractor enc 𝒜)
  let Q' := (p.N + 1) * (Q + 2 * a)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (Q' + 6 * p.N * a) * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (opener p.C B x.1 x.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure + guesses p Q' (3 * a) + Hashed.clashes p Q
/-- The same in the mean over a uniform function in place of ExpandA. The hash, the primitives, the codes and the adversary may depend on it. -/
def UniformExpand : Prop := ∀ (p : Setup) (π : (Rho → Mat) → Primitives) [∀ E, Inhabited (π E).kem.CT] [∀ E, Inhabited (π E).sig.Sig]
  (enc : ∀ E, Hashed.Text p (π E) → Bytes) (enc₀ : ∀ E, Gyre.Links.Text p (π E).bare → Bytes) (H : (Rho → Mat) → Bytes → Out)
  (𝒜 : ∀ E, Hashed.Adversary p (π E)) (NG N Q a L : ℕ), p.Ok → (∀ E, Function.Injective (enc E)) → (∀ E, Function.Injective (enc₀ E)) →
  (∀ E, Hashed.Counted (enc E) band (H E) E (𝒜 E) Q a) → Q ≤ 2 ^ 250 → a ≤ 2 ^ 250 → 6 ≤ L →
  let B E := Hashed.client (enc E) band (H E) E NG N (𝒜 E); let S E := simulator (enc₀ E) band (H E) E (Hashed.extractor (enc E) (𝒜 E))
  let Q' := (p.N + 1) * (Q + 2 * a)
  (𝔼 E, chance p.C False (B E)) ≤
    (𝔼 E, (∑ g ∈ range NG, (World.plain (H E) E).euf65 true L (toStock _ L (toBand (H E) E g N (S E))) +
      ∑ i ∈ p.Cᶜ, (π E).sig.euf Env.closed (forger p.C (B E) i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, (π E).kem.cca Env.closed (opener p.C (B E) x.1 x.2) +
      #(p.Cᶜ ×ˢ p.Cᶜ) * (π E).failure)) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299) + (Q' + 6 * p.N * a) * luck p + guesses p Q' (3 * a) + Hashed.clashes p Q
end Gyre.Band.Links
