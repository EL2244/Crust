import Gyre.Records.Statement.Simulator
import Gyre.Standard.Statement
/-! # Real links with resharing: the count of requests, `t₁` alone, and FIPS 204 as written

The scope, the model and the names are those of `Gyre.Records.Statement.Simulator`. `NG` bounds the key generations and `N` the signing attempts
of a win, `Q` the calls of the oracle and `a` the moves, and `L` the signer's loop. The step to `t₁` alone asks for `n` more signatures, about
`2 ^ 38` since the cone is void below `2 ^ 37.5`, and solves the linear programs of `Common.LowBits` for each key generation. `pre` is the prefix of the probed
messages and `R` the solver.

The step to FIPS 204 has the premises and terms in the header of `Gyre.Standard.Statement`: `X` holds two fixed functions in place of SHAKE256
and SHAKE128, `b` bounds the standard's loops, and the term of each key generation holds `N + n + 3` distinguishers of SHAKE256. The adversary wins
there with bytes that Verify_internal accepts. The oracle for cSHAKE256 stays a random function that is independent of `X`. -/
noncomputable section
namespace Gyre.Records
open Common Classical Fips204
open Finset hiding image
open Gyre.Engine (Setup Suite gyre)
open Gyre.Reshare (luck toOnline)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The terms of the oracles: the luck of the ideal game, guesses and collisions. -/
def oracleTerms (p : Setup) (π : Primitives) (Q a : ℕ) : ℝ := (Q + (p.N + p.T) * a) * luck p + guesses p π Q a
/-- An adversary that returns the bytes of a signature. -/
abbrev Attacker (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Label p π × Bytes × Bytes)
/-- The parties and the adversary as one client of the service, with the standard's verifier on the standard's encoding of the key. -/
def onBytes (X : Xof) (b : Bound) (enc : Text p π → Bytes) (Γ : Suite) (NG N : ℕ) (𝒜 : Attacker p π) : Client p.N π := fun keys => do
  let ((name, m, sig), s) ← aside In.law ((𝒜 keys).serve (answer enc Γ X.out (matrixOf X.G b)) ⟨[], [], [], []⟩)
  pure (verifyInternal ml65 X b (Standard.publicKey X b name.bare) m sig = some true ∧
    (∃ i, (s.stored i name).isSome) ∧ name.bare.Fit ∧ s.Protects name.root ∧ ¬ s.Excused name.root m ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N)
/-- The adversary with its signature decoded. -/
def decoded (𝒜 : Attacker p π) : Adversary p π := fun keys => (fun r => (r.1, r.2.1, decodeSig r.2.2)) <$> 𝒜 keys

/-- Each forger of the stock signer asks for at most `N` signatures. -/
def Asks : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E (𝒜 : Adversary p π) (N L g : ℕ) pk,
  (Online.toStock (.plain H E) L (toOnline H E g N (simulator enc gyre H E 𝒜)) pk).Calls Sum.isRight N
/-- The bound against the game with `t₁` alone. It adds, for each key generation, the share of atypical keys (a premise for fixed
functions), the cone and a guess of a probed message. Its forger asks for at most `N + n` signatures. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (NG N Q a L n : ℕ) pre (R : LowBits.Solver), Fair p π enc 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc gyre H E NG N 𝒜; let F g := toOnline H E g N (simulator enc gyre H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 false L (LowBits.reduce W pre R n (Online.toStock W L (F g))) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (F g) τ)) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299) + linkTerms B + oracleTerms p π Q a ∧
  ∀ g pk, (LowBits.reduce W pre R n (Online.toStock W L (F g)) pk).Calls Sum.isRight (N + n)
/-- From the real parties to the standard's signer, with `N` terms of ML-DSA-65's own MLWE instance for each key generation. -/
def ToStandard : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) X b (𝒜 : Attacker p π)
  (NG N Q a n : ℕ) pre R, Fair p π enc (decoded 𝒜) Q a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := Fixed.plain X b; let H := X.out; let E := matrixOf X.G b
  let F g := toOnline H E g N (simulator enc gyre H E (decoded 𝒜))
  chance p.C False (onBytes X b enc gyre NG N 𝒜) ≤
    ∑ g ∈ range NG, (Standard.forging X b pre R n false (Online.toStock W b.tries (F g)) N +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false b.tries (F g) τ)) +
    NG * Standard.shortLoss X b N + linkTerms (client enc gyre H E NG N (decoded 𝒜)) + oracleTerms p π Q a ∧
  ∀ g, Standard.Requests X b pre R n (Online.toStock W b.tries (F g)) N
end Gyre.Records
