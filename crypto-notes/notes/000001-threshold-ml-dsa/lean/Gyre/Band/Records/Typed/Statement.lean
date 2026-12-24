import Gyre.Records.Statement.Reader
import Gyre.Band.Reshare.Statement
import Common.LowBits.Statement
/-! # Wide masks on the party with typed inputs, for many records and resharing: down to the stock signer

The parties of `Gyre.Records.Statement.Typed` run the circuit with wide masks. No lattice problem appears beside the unforgeability of ML-DSA-65,
the identity signatures and the KEM. In `Gyre.Records.Statement`, read `Typed` for the game, `Provider` for signatures and links, `Meanings` and `Reader`
for the extractor and the premises `Fair`, and `Simulator` for the simulator and the terms `guesses` and `linkTerms`. `Gyre.Band` goes on to the stock signer.

Scope. The corrupt set is fixed. Two premises lie inside the game. No honest newcomer is handed a share of any key from a committee beyond its bound,
and a run with one such hand-over is outside the claims for all keys. A link key cannot be named before it is shown, and no term prices a guess of it.
A corrupt member also needs a place: its number must not pass the number of corrupt parties, which holds once these are padded to `p.T`.
A key is protected while each committee that takes it from a fit one is within its bound. A message is excused once `T` members of one fit committee in the
key's tree are corrupt or have approved it for their record, in any batches. That committee may have handed the key on, or be one with `T = 3` that the
adversary chose as caller. Unlike the specification, the model notes the form of the masks in no job, digest or share, so a run in which any key uses
short masks is outside. Nothing is erased. Progress, robust openings and the strong form are not claimed.

Model. cSHAKE256 is a random oracle, independent of `H`, ExpandA and the primitives, with classical calls; the terms in `Q` are its price. The
parties' seeds and nonces are fresh draws. `euf65` is the signer on ideal draws of its key and nonces, with all of `t` shown (`true`) or `t₁`
alone (`false`). Messages are the strings that the internal signer takes, no claim says that the requests keep a prefix, and none reaches the bytes
of FIPS 204. The mean over `ρ` is a term of the bound. It is void for some functions and an assumption for a fixed one such as SHAKE128. It is small for
a random ExpandA (`UniformExpand` and `UniformHighBits`, whose premise no fixed function meets). The step to `t₁` alone asks for `n` more signatures,
about `2 ^ 38`, where the cone is at most `2 ^ -256`; it is void below about `2 ^ 37.5`. No claim here ends at `t₁` alone with a number for each term: the share of
atypical keys has one for a random `H` only, which `Gyre.Band.Records` uses on ideal digests.

Cost. No claim counts time. `Gyre.Records.Typed.Requests` counts the signatures and decapsulations that the solvers ask for. Each solver draws seeds with
`2 * π.seats * π.slots` encapsulations. The forger of ML-DSA-65 does so twice, and it first draws `p.procs * p.N` keys and
`p.procs * (p.rows + 16) * (p.f + 1)` values, where `Fair` does not cap `p.procs`. `enc₀` encodes the signed texts of the game with ideal digests, which lies
between the parties and the engine. The numberings `Record.number` and `Typed.mark` (of `Meanings`) are picked by choice. The proofs use of all three only
that they are one to one, so any efficient such map serves.

Sizes. `Figures` gives the size of `oracle` and of the term on ExpandA. There are `2 * π.seats * π.slots` links, each with one term of IND-CCA security and
one of failure, and one term of forgery for each honest party. At the rate of ML-KEM-1024 and 128 seats, failures cost `2 ^ -146` in all for `2 ^ 20` slots
and `2 ^ -126` for `2 ^ 40`.

Names. `NG` bounds the key generations of all records and `N` the signing attempts of a win, and the adversary drives both as caller. `Q` counts the calls
of the oracle, with those of the parties, which make up to `3 * p.N ^ 2 + 7 * p.N + 8` in a move. `a` counts the moves, `L` the signer's loop and `n` the probes.
`p.N` counts the honest parties and the places of corrupt ones, `p.T` and `π.seats` cap the size of a committee, and `π.slots` the link keys of honest parties. -/
noncomputable section
namespace Gyre.Band.Records.Typed
open Common Classical Gyre.Records Gyre.Records.Typed
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)
open Finset hiding image
open scoped BigOperators

/-- The terms for the oracle. -/
def oracle (p : Setup) (π : Primitives) (Q a : ℕ) : ℝ := let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  (Q' + (p.N + p.T) * a') * luck p + guesses p π.bare Q' a' + clashes p Q
/-- One term for the stock signer for each key generation, whose forger asks for at most `N` signatures. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L : ℕ), Typed.Fair p π enc enc₀ mat band H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracle p π Q a ∧
  ∀ g pk, (toStock W L (toBand H E g N S) pk).Calls Sum.isRight N
/-- The same against the game with `t₁` alone. It adds, for each key generation, the share of atypical keys (a premise for fixed
functions), the cone and a guess of a probed message. Its forger asks for at most `N + n` signatures. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L n : ℕ) pre (R : LowBits.Solver),
  Typed.Fair p π enc enc₀ mat band H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Typed.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (toStock W L (toBand H E g N S))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracle p π Q a ∧
  ∀ g pk, (LowBits.reduce W pre R n (toStock W L (toBand H E g N S)) pk).Calls Sum.isRight (N + n)
/-- The mean over any finite space of functions in place of ExpandA, each of whose values is uniform. The hash, the primitives and
the adversary may depend on the function. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).kem.CT] [∀ ω, Inhabited (π ω).kem.EK] [∀ ω, Inhabited (π ω).sig.Sig] enc
  (enc₀ : ∀ ω, Text p (π ω).bare → Bytes) (mat : Ω → _) (H : Ω → Bytes → Out) (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N Q a L : ℕ),
  (∀ ω, Typed.Fair p (π ω) enc (enc₀ ω) (mat ω) band (H ω) (E ω) (𝒜 ω) Q a) → 6 ≤ L →
  let B ω := Typed.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  let S ω := simulator (enc₀ ω) band (H ω) (E ω) (extractor enc (mat ω) band (H ω) (E ω) (𝒜 ω))
  (𝔼 ω, chance p.C False (B ω)) ≤
    (𝔼 ω, (∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (toStock _ L (toBand (H ω) (E ω) g N (S ω))) + linkTerms (B ω) +
      oracle p (π ω) Q a)) + NG * (N / 2 ^ 199 + N / 2 ^ 299)
/-- The same mean against the game with `t₁` alone. The share of atypical keys stays a term with no number, since the hash is fixed in each term. -/
def UniformHighBits : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).kem.CT] [∀ ω, Inhabited (π ω).kem.EK] [∀ ω, Inhabited (π ω).sig.Sig] enc
  (enc₀ : ∀ ω, Text p (π ω).bare → Bytes) (mat : Ω → _) (H : Ω → Bytes → Out) (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N Q a L n : ℕ) pre
  (R : LowBits.Solver), (∀ ω, Typed.Fair p (π ω) enc (enc₀ ω) (mat ω) band (H ω) (E ω) (𝒜 ω) Q a) → 6 ≤ L →
  let W ω := World.plain (H ω) (E ω); let B ω := Typed.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  let S ω := simulator (enc₀ ω) band (H ω) (E ω) (extractor enc (mat ω) band (H ω) (E ω) (𝒜 ω))
  (𝔼 ω, chance p.C False (B ω)) ≤
    (𝔼 ω, (∑ g ∈ range NG, (W ω).euf65 false L (LowBits.reduce (W ω) pre R n (toStock (W ω) L (toBand (H ω) (E ω) g N (S ω)))) +
      NG * LowBits.atypical (W ω) pre Stock.key L + linkTerms (B ω) + oracle p (π ω) Q a)) +
    NG * (LowBits.cone n + n / 2 ^ 512 + N / 2 ^ 199 + N / 2 ^ 299)
/-- The sizes of the terms. For committees of at most 128 members, within the caps of `Fair` on parties, rows and slots, and with equal link keys at most
`2 ^ -250`, `oracle` is at most `2 ^ -84` at `Q = 2 ^ 128` and `a = 2 ^ 64`. With `2 ^ 23` rows or more, it is at least `2 ^ -86` there for 128 members with a
bound of 62 or more, and void at `Q = 2 ^ 86` for 256 members with a bound of 126 or more. It is void at `Q = 2 ^ 208` for 128 members at the caps on parties
and slots. The term on ExpandA in the mean forms is at most `2 ^ -128` exactly if `NG * N < 2 ^ 71`. -/
def Figures : Prop :=
  (∀ (p : Setup) (π : Primitives) (Q a : ℕ), p.T ≤ 128 → p.N ≤ 2 ^ 20 → p.rows ≤ 2 ^ 24 → π.slots ≤ 2 ^ 40 → π.clash ≤ 1 / 2 ^ 250 →
    Q ≤ 2 ^ 128 → a ≤ 2 ^ 64 → oracle p π Q a ≤ 1 / 2 ^ 84) ∧
  (∀ (p : Setup) π a, p.T = 128 → 62 ≤ p.f → 2 ^ 23 ≤ p.rows → 1 / 2 ^ 86 ≤ oracle p π (2 ^ 128) a) ∧
  (∀ (p : Setup) π a, p.T = 256 → 126 ≤ p.f → 2 ^ 23 ≤ p.rows → 1 ≤ oracle p π (2 ^ 86) a) ∧
  (∀ (p : Setup) (π : Primitives) a, p.T = 128 → p.N = 2 ^ 20 → π.slots = 2 ^ 40 → 1 ≤ oracle p π (2 ^ 208) a) ∧
  ∀ NG N : ℕ, (NG : ℝ) * (N / 2 ^ 199 + N / 2 ^ 299) ≤ 1 / 2 ^ 128 ↔ NG * N < 2 ^ 71
end Gyre.Band.Records.Typed
