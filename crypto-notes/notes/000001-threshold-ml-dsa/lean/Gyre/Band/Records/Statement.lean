import Gyre.Records.Statement.Standard
import Common.LowBits.Mean.Statement
/-! # Wide masks on real links, with many records and resharing

The parties of `Gyre.Records.Statement.Real` run the circuit with wide masks. The masks cost no MLWE term. Each bound has terms for the
unforgeability of ML-DSA-65, for the identity signatures and the KEM (lattice terms for ML-DSA-87 and ML-KEM-1024), for the oracle, and for ExpandA.

Where to read. In `Gyre.Records.Statement`, `Real` has the game, `Provider` the service, `Simulator` the simulator, the premises `Fair` and the terms,
`Standard` the game on bytes and the names of the counts, and `Keeps` the claim that a move keeps the key. The part on wide masks is in
`Gyre.Band.Statement` (the attempt, `toStock` and `irregular`), `Gyre.Band.Circuit`, `Gyre.Band.Engine` (`band`) and `Gyre.Band.Reshare` (`toBand`).
`Gyre.Standard.Statement` has `forging`, `bandLoss` and `Requests`.

Model. Corruption is static, digests and seeds are ideal, and cSHAKE256 is a random oracle with classical calls, which the simulator programs and
observes. The game makes two tests that no party can make. A newcomer refuses each hand-over from a committee beyond its bound, so a run with such
a hand-over is outside the claims for all keys, also for keys that the committee never held. The service refuses to encapsulate to an honest link
key before that key is shown, and no term prices a guess of it.

Counts. `NG` and `N` count all keys together: the key generations of all committees and the attempts under all names, fit or not. Each key
generation pays its terms at the whole `N`. For `2 ^ 20` keys with `2 ^ 40` attempts each, the term on a random ExpandA is `2 ^ -119` and the term for a
repeated `rnd` in `ToStandard` is about `2 ^ -116`, where sums by key would give `2 ^ -139` and about `2 ^ -155`. Each forger may ask for `N` signatures,
so a limit of `2 ^ 64` requests covers `2 ^ 64` attempts under all keys together. A signature takes a little over 5 attempts in sets of one and about
16.5 in sets of 16 (computed, no claim), so this is about `2 ^ 61.6` or `2 ^ 60` signatures.

ExpandA. The mean over `ρ` is a term of the bound. It is small for a random ExpandA (`UniformExpand`, `AtRandom`) and void for some functions. For a
fixed function such as SHAKE128 its size is a heuristic and no hardness assumption. We know no efficient test of it, since `irregular` is a supremum
over all hashes, keys and messages and `fine` a sum over all frequencies. No claim derives it from pseudorandomness or from the unforgeability of
ML-DSA. The number `2 ^ -199` does not apply to the bounded ExpandA in `ToStandard`.

Random functions. Three claims take the mean over a uniform table of `H` and a uniform ExpandA. `AtRandomOuter` and `AtRandomSigned` are the forms to
quote, since the lower integral on the left of `AtRandom` can be 0 for a chance that is not measurable in the table. In all three the term of the signer
is a mean of games on fixed functions. No claim ties it to the game in the random oracle model (`World.rom.euf65`), or counts how often the forger
evaluates `H` and ExpandA. `Common.LowBits.Mean.Witness.tie` gives such a tie only for programs whose one oracle is `H`. The adversary has no call to `H`
in this model: it is chosen after the table, as are the primitives and `enc`. No claim shows that the two sides are measurable in the table. It holds, by an
argument outside Lean, where the adversary, the primitives and `enc` are fixed programs that read finitely many values of `H` in a run, and the rows of a job do
not read
`Record.number`, which is an arbitrary choice for each instance of the primitives. A run is then a finite path of draws and reads, and there are countably many
paths. So each chance is a countable sum of constants times indicators of finitely many values of `H`, which is measurable and lies in [0, 1], and each side is
a finite signed sum of such chances and of constants.
`Gyre.Band.Records.Witness.Means` shows it for one adversary that wins with no key generation.

Further limits. A copy of the memory of a running process is outside the model. All parties use wide masks: no job, record or share notes the form
of the masks, so parties that hold keys of both forms are outside. No claim with ideal digests counts the calls of the solvers in `linkTerms`, and `Fair` does not cap
`p.procs`, which sets the first draws of the simulator. At `2 ^ 24` rows the luck of one call is under `2 ^ -217` up to 128 members, above `2 ^ -164` at
200 members with bound 66, and above `2 ^ -112` at 256 with bound 85. The strong form, progress and running time are not claimed. -/
noncomputable section
namespace Gyre.Band.Records
open Common Classical Fips204 Gyre.Records
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)
open MeasureTheory (Integrable)
open scoped BigOperators

/-- One term for the stock signer for each key generation, whose forger asks for at most `N` signatures. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (NG N Q a L : ℕ), Fair p π enc 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc band H E NG N 𝒜
  let F g := toStock W L (toBand H E g N (simulator enc band H E 𝒜))
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (F g) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracleTerms p π Q a ∧
  ∀ g pk, (F g pk).Calls Sum.isRight N
/-- The same against the game with `t₁` alone. It adds, for each key generation, the share of atypical keys (a premise for fixed
functions), the cone and a guess of a probed message. Its forger asks for at most `N + n` signatures, and `R` solves its linear programs. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (NG N Q a L n : ℕ) pre (R : LowBits.Solver), Fair p π enc 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc band H E NG N 𝒜
  let F g := LowBits.reduce W pre R n (toStock W L (toBand H E g N (simulator enc band H E 𝒜)))
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 false L (F g) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracleTerms p π Q a ∧
  ∀ g pk, (F g pk).Calls Sum.isRight (N + n)
/-- From the real parties to the standard's signer, with no MLWE term for the masks. The target is Sign_internal on any string, and not the
external ML-DSA.Sign. For each key generation, `forging` holds the forger with `N + n` requests (`n` about `2 ^ 38`), `N + n + 3` distinguishers of
SHAKE256, `(N + n) ^ 2 / 2 ^ 256` for a repeated `rnd` (`2 ^ -124` at `N = 2 ^ 66`), the chances that ExpandA or SampleInBall runs out, and the added terms
of `FromHighBits`. No claim gives a number for the atypical keys, for `bandLoss` or for the samplers on SHAKE. -/
def ToStandard : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) X b (𝒜 : Attacker p π)
  (NG N Q a n : ℕ) pre R, Fair p π enc (decoded 𝒜) Q a → 6 ≤ b.tries → b.ball ≤ 256 →
  let H := X.out; let E := matrixOf X.G b
  let F g := toStock (Fixed.plain X b) b.tries (toBand H E g N (simulator enc band H E (decoded 𝒜)))
  chance p.C False (onBytes X b enc band NG N 𝒜) ≤ ∑ g ∈ range NG, Standard.forging X b pre R n false (F g) N +
    NG * Standard.bandLoss X b N + linkTerms (client enc band H E NG N (decoded 𝒜)) + oracleTerms p π Q a ∧
  ∀ g, Standard.Requests X b pre R n (F g) N
/-- The mean over any finite space of functions in place of ExpandA, each of whose values is uniform, with `t` given. The hash, the primitives
and the adversary may depend on the function. The term of the signer is a mean of games on fixed functions. It is no named instance: one
matrix for all seeds meets the premise, and so does a uniform function. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).sig.Sig] (enc : ∀ ω, Text p (π ω) → Bytes) (H : Ω → Bytes → Out)
  (𝒜 : ∀ ω, Adversary p (π ω)) (NG N Q a L : ℕ), (∀ ω, Fair p (π ω) (enc ω) (𝒜 ω) Q a) → 6 ≤ L →
  let B ω := client (enc ω) band (H ω) (E ω) NG N (𝒜 ω)
  let F ω g := toStock (.plain (H ω) (E ω)) L (toBand (H ω) (E ω) g N (simulator (enc ω) band (H ω) (E ω) (𝒜 ω)))
  (𝔼 ω, chance p.C False (B ω)) ≤
    (𝔼 ω, (∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (F ω g) + linkTerms (B ω) + oracleTerms p (π ω) Q a)) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299) ∧
  ∀ ω g pk, (F ω g pk).Calls Sum.isRight N
/-- Against the game with `t₁` alone, in the mean over a uniform table of `H` and a uniform ExpandA. The terms on atypical keys and on the matrix
become numbers. The primitives, `enc` and the adversary may depend on both functions. The integrals are lower integrals, so the bound limits
adversaries whose chance is measurable in the table. The right side cuts the sum of signed terms at 0 at each table. The term of the signer is a mean
of games on fixed functions, and no named instance. -/
def AtRandom : Prop := ∀ (p : Setup) (π : (Bytes → Out) → (Rho → Mat) → Primitives) [∀ H E, Inhabited (π H E).sig.Sig]
  (enc : ∀ H E, Text p (π H E) → Bytes) (𝒜 : ∀ H E, Adversary p (π H E)) (NG N Q a L : ℕ) pre (R : LowBits.Solver),
  (∀ H E, Fair p (π H E) (enc H E) (𝒜 H E) Q a) → 814 ≤ L → L ≤ 2 ^ 64 →
  let B H E := client (enc H E) band H E NG N (𝒜 H E)
  let F H E g := LowBits.reduce (.plain H E) pre R (2 ^ 38) (toStock _ L (toBand H E g N (simulator (enc H E) band H E (𝒜 H E))))
  ∫⁻ H, .ofReal (𝔼 E, chance p.C False (B H E)) ∂LowBits.Mean.tables ≤
    ∫⁻ H, .ofReal (𝔼 E, (∑ g ∈ range NG, (World.plain H E).euf65 false L (F H E g) + linkTerms (B H E) + oracleTerms p (π H E) Q a))
      ∂LowBits.Mean.tables + .ofReal (NG * (1 / 2 ^ 202 + N / 2 ^ 199 + N / 2 ^ 299)) ∧
  ∀ H E g pk, (F H E g pk).Calls Sum.isRight (N + 2 ^ 38)

section Means
variable (p : Setup) (π : (Bytes → Out) → (Rho → Mat) → Primitives) [∀ H E, Inhabited (π H E).sig.Sig] (enc : ∀ H E, Text p (π H E) → Bytes)
  (𝒜 : ∀ H E, Adversary p (π H E)) (NG N Q a L : ℕ) (pre : Bytes) (R : LowBits.Solver) (H : Bytes → Out)
/-- The left side of `AtRandom` at the table `H`: the chance to forge, in the mean over a uniform ExpandA. -/
def winsAt : ℝ := 𝔼 E, chance p.C False (client (enc H E) band H E NG N (𝒜 H E))
/-- The right side of `AtRandom` at the table `H`, without the numbers: the terms of its forgers, of the primitives and of the oracle.
`AtRandom` counts the requests of these forgers. -/
def termsAt : ℝ :=
  let F E g := LowBits.reduce (.plain H E) pre R (2 ^ 38) (toStock _ L (toBand H E g N (simulator (enc H E) band H E (𝒜 H E))))
  𝔼 E, (∑ g ∈ range NG, (World.plain H E).euf65 false L (F E g) + linkTerms (client (enc H E) band H E NG N (𝒜 H E)) +
    oracleTerms p (π H E) Q a)
end Means
/-- The outer form, for every adversary. Under each measurable function `G` above the terms, some measurable function `F` above the chance to forge
meets the bound. The right side cuts `G` at 0 at each table. -/
def AtRandomOuter : Prop := ∀ (p : Setup) (π : (Bytes → Out) → (Rho → Mat) → Primitives) [∀ H E, Inhabited (π H E).sig.Sig]
  (enc : ∀ H E, Text p (π H E) → Bytes) (𝒜 : ∀ H E, Adversary p (π H E)) (NG N Q a L : ℕ) pre (R : LowBits.Solver),
  (∀ H E, Fair p (π H E) (enc H E) (𝒜 H E) Q a) → 814 ≤ L → L ≤ 2 ^ 64 →
  ∀ G : (Bytes → Out) → ℝ, Measurable G → (∀ H, termsAt p π enc 𝒜 NG N Q a L pre R H ≤ G H) →
  ∃ F : (Bytes → Out) → ℝ, Measurable F ∧ (∀ H, winsAt p π enc 𝒜 NG N H ≤ F H) ∧
    ∫⁻ H, .ofReal (F H) ∂LowBits.Mean.tables ≤
      ∫⁻ H, .ofReal (G H) ∂LowBits.Mean.tables + .ofReal (NG * (1 / 2 ^ 202 + N / 2 ^ 199 + N / 2 ^ 299))
/-- The form with true means, where both sides are integrable in the table. Signed terms are not cut. -/
def AtRandomSigned : Prop := ∀ (p : Setup) (π : (Bytes → Out) → (Rho → Mat) → Primitives) [∀ H E, Inhabited (π H E).sig.Sig]
  (enc : ∀ H E, Text p (π H E) → Bytes) (𝒜 : ∀ H E, Adversary p (π H E)) (NG N Q a L : ℕ) pre (R : LowBits.Solver),
  (∀ H E, Fair p (π H E) (enc H E) (𝒜 H E) Q a) → 814 ≤ L → L ≤ 2 ^ 64 →
  let f := winsAt p π enc 𝒜 NG N; let g := termsAt p π enc 𝒜 NG N Q a L pre R
  Integrable f LowBits.Mean.tables → Integrable g LowBits.Mean.tables →
  ∫ H, f H ∂LowBits.Mean.tables ≤ ∫ H, g H ∂LowBits.Mean.tables + NG * (1 / 2 ^ 202 + N / 2 ^ 199 + N / 2 ^ 299)
end Gyre.Band.Records
