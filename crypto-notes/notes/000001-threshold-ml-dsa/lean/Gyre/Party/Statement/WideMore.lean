import Gyre.Party.Statement.Linked
import Gyre.Standard.Statement
/-! # Wide masks on bytes: the count of requests, `t₁` alone, FIPS 204 as written, and a uniform ExpandA

The scope and the names are those of `Gyre.Party.Statement.Wide`. The steps to `t₁` alone ask for `n` more signatures, about `2 ^ 38` for
the cone to be small, and solve the linear programs of `Common.LowBits` for each key generation. `pre` is the prefix of the probed messages and `R`
the solver, `X` holds two fixed functions in the places of SHAKE128 and SHAKE256, and `b` the bounds of the standard's loops. `Ends`, which tells that ExpandA
ends, is free: the claims hold for each. `Q'` counts the calls of the label for link seeds.

The step to FIPS 204 has the premises in the header of `Gyre.Standard.Statement`. For each key generation its term holds `N + n + 3`
distinguishers of SHAKE256, each of which reruns the probes, `(N + n)^2 / 2^256`, and the chances that the key is
atypical or that a loop runs out. The last covers the forger's own commitment hash, so it is an assumption on SHAKE256. Its game is `Sign_internal` on any string, and it has content only for `b` at or above `Bound.least` with at most 13107 tries.
cSHAKE256 is a random function independent of the fixed `X`. The win is read on a decoded signature, to which `Decodes` passes from
`Verify_internal` on bytes. The number `2^-199` of `WideUniform` does not apply to the term on ExpandA in `WideStandard`. Link seeds are
drawn, apart from `WideLinked`. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Engine Classical
open Finset hiding image
open scoped BigOperators

variable (p : Setup) (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes)
  (𝒜 : Party.Adversary)
/-- The forger of the signer with `t` shown, for key generation `g`. -/
def wideForger (N L g : ℕ) := Band.toStock (.plain H E) L (Band.Engine.toBand H E g N (Gyre.Keyed.simulator enc₀ Band.Engine.band H E
  (Gyre.Keyed.Typed.extractor enc (mat E) Band.Engine.band H E (translator κ true H E Ends 𝒜))))
/-- The terms for the identity keys, the links and failures of the KEM. -/
def wideKeys (NG N : ℕ) : ℝ := Band.Keyed.primitives p (Gyre.Keyed.Typed.client enc (mat E) Band.Engine.band H E NG N (translator (p := p) κ true H E Ends 𝒜))
/-- The terms for the random functions. -/
def wideRest (Q a F G : ℕ) : ℝ := Band.Keyed.oracle p (callsOf p Q a F) (movesOf p a G) + twins (callsOf p Q a F) + Drawn.guessed p Q a
/-- The game on the specification's machine with wide masks. -/
abbrev wideGame (NG N : ℕ) : ℝ := Party.game p κ (fun g => machine (Party.oracles κ g) H E Ends true) H E NG N 𝒜
/-- The forger in `wideBound` asks for at most `N` signatures. -/
def WideAsks : Prop := ∀ p κ H E Ends enc₀ 𝒜 (N Q a F G L : ℕ), WidePremises p κ enc₀ 𝒜 Q a F G L →
  ∀ g pk, (wideForger p κ H E Ends enc₀ 𝒜 N L g pk).Calls Sum.isRight N
/-- Against the signer on ideal draws with `t₁` alone. The share of atypical keys is a premise for fixed functions. -/
def WideHighBits : Prop := ∀ p κ H E Ends enc₀ 𝒜 (NG N Q a F G L n : ℕ) pre R, WidePremises p κ enc₀ 𝒜 Q a F G L → let W := World.plain H E
  wideGame p κ H E Ends 𝒜 NG N ≤ ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (wideForger p κ H E Ends enc₀ 𝒜 N L g)) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + wideKeys p κ H E Ends 𝒜 NG N + wideRest p Q a F G ∧
  ∀ g pk, (LowBits.reduce W pre R n (wideForger p κ H E Ends enc₀ 𝒜 N L g) pk).Calls Sum.isRight (N + n)
/-- Against FIPS 204 as written, with the terms of `Gyre.Standard`. -/
def WideStandard : Prop := ∀ p κ Ends enc₀ 𝒜 (NG N Q a F G n : ℕ) X b pre R, b.ball ≤ 256 → WidePremises p κ enc₀ 𝒜 Q a F G b.tries →
  let H := X.out; let E := Fips204.matrixOf X.G b
  wideGame p κ H E Ends 𝒜 NG N ≤ ∑ g ∈ range NG, Standard.forging X b pre R n false (wideForger p κ H E Ends enc₀ 𝒜 N b.tries g) N +
    NG * Standard.bandLoss X b N + wideKeys p κ H E Ends 𝒜 NG N + wideRest p Q a F G ∧
  ∀ g, Standard.Requests X b pre R n (wideForger p κ H E Ends enc₀ 𝒜 N b.tries g) N
/-- The same with link seeds derived as in the code. -/
def WideLinked : Prop := ∀ p κ Ends enc₀ (𝒜 : Linked.Adversary) (NG N Q Q' a F G n : ℕ) X b pre R, (∀ k, (𝒜 k).Calls Sum.isRight Q') → b.ball ≤ 256 →
  WidePremises p κ enc₀ (Linked.plain 𝒜) Q a F G b.tries → let H := X.out; let E := Fips204.matrixOf X.G b
  Linked.game p κ (fun g => machine (Party.oracles κ g) H E Ends true) H E NG N 𝒜 ≤
    ∑ g ∈ range NG, Standard.forging X b pre R n false (wideForger p κ H E Ends enc₀ (Linked.plain 𝒜) N b.tries g) N +
    NG * Standard.bandLoss X b N + wideKeys p κ H E Ends (Linked.plain 𝒜) NG N + wideRest p Q a F G + (p.N * Q' + p.N ^ 2) / 2 ^ 512 ∧
  ∀ g, Standard.Requests X b pre R n (wideForger p κ H E Ends enc₀ (Linked.plain 𝒜) N b.tries g) N
/-- A signature on bytes that the standard's verifier accepts meets the rule for winning once decoded. -/
def Decodes : Prop := ∀ X b (k : Sharing) (m sig : Bytes), b.ball ≤ 256 →
  Fips204.verifyInternal Fips204.ml65 X b (Fips204.pkOf false ((k.rho, Fips204.matrixOf X.G b k.rho), k.t)).1 m sig = some true →
  accepts (M := Prog Empty fun _ => Unit) (fun x => pure (X.out x)) 55 (.of (k.rho, Fips204.matrixOf X.G b k.rho) k.t) m (Fips204.decodeSig sig) = pure True
/-- In the mean over a finite space of functions with uniform values in place of ExpandA, on which all else may depend. -/
def WideUniform : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ p (κ : Ω → Fixed) (H : Ω → Bytes → Out) (Ends : Ω → Rho → Prop) (enc₀ : ∀ ω, Gyre.Keyed.Text p (prims (κ ω)).bare → Bytes)
  (𝒜 : Ω → Party.Adversary) (NG N Q a F G L : ℕ), (∀ ω, WidePremises p (κ ω) (enc₀ ω) (𝒜 ω) Q a F G L) →
  (𝔼 ω, wideGame p (κ ω) (H ω) (E ω) (Ends ω) (𝒜 ω) NG N) ≤
    (𝔼 ω, (∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (wideForger p (κ ω) (H ω) (E ω) (Ends ω) (enc₀ ω) (𝒜 ω) N L g) +
      wideKeys p (κ ω) (H ω) (E ω) (Ends ω) (𝒜 ω) NG N)) + NG * (N / 2 ^ 199 + N / 2 ^ 299) + wideRest p Q a F G
end Gyre.Party.Bridge
