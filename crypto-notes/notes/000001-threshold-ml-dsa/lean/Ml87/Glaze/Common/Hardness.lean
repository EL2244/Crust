import Ml87.Common.Hardness
import Ml87.Common.Dist
-- A copy of a part of `Common.Hardness` at the constants of ML-DSA-87.
/-! # Further assumptions

These are some of the problems that Glaze's bounds name beside those of `Ml87.Common.Hardness`. Grid MLWE, the PRF under many keys and the engine's lattice
problems are defined where they are used. The header of `Ml87.Common.Hardness` holds here too: each term is the advantage of one written
program, no running time is counted, calls are classical, and the advantage of a decision problem carries a sign. The claims read `Kem`, `Kem.cca` and
`collision`. A collision under a fixed hash exists, so that term has content through its written reduction alone. `Ladder/Statement/OneOracle` reads `Ball` and `ballLaw`, and it holds the step to the published form of
SelfTargetMSIS, which `JointTest/Statement/Published` reads. `JointTest/Statement/Share` reads `Ball` too. `nma` serves Glaze's proofs alone. -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q : Type} {R : Q → Type}

/-! ## Challenges -/
/-- The challenges of ML-DSA-87: 60 coefficients `±1` and the others 0. -/
def Ball : Finset (Fin 256 → ℤ) := (Fintype.piFinset fun _ => {-1, 0, 1}).filter fun c => #{i | c i ≠ 0} = 60
/-- The distribution of the challenge for a uniform answer of the hash. It is within `2^-331` of uniform on `Ball` (`Ladder.UniformBall`). -/
def ballLaw : PMF (Fin 256 → ℤ) := sampleInBall <$> unif Out
/-! ## Unforgeability of a signature scheme -/
namespace SigScheme
variable (Γ : SigScheme Q R) (E : Env Q R)
/-- UF-NMA: forge on any message, given the public key alone. -/
def nma (B : Γ.PK → Prog Q R (Bytes × Γ.Sig)) : ℝ := E.Pr do
  let k ← Γ.keygen; let (m, s) ← B k.1
  Γ.verify k.1 m s
end SigScheme
namespace World
variable (W : World)
/-- UF-NMA of ML-DSA's verifier with a limit of `ω` hints, under a key drawn from `χ`. -/
def nma (full : Bool) (χ : PMF Pair) (ω : ℕ) := (W.mldsa full χ 0 ω).nma W.env
end World

/-! ## Other primitives -/
/-- A key encapsulation mechanism with keys in `K`, such as ML-KEM. -/
structure Kem (Q : Type) (R : Q → Type) (K : Type) where
  (EK DK CT : Type) (keygen : Prog Q R (EK × DK)) (encaps : EK → Prog Q R (CT × K)) (decaps : DK → CT → Prog Q R K)
/-- IND-CCA: tell the encapsulated key from a uniform one, with decapsulation of every other ciphertext. -/
def Kem.cca {K : Type} [Fintype K] [Nonempty K] (kem : Kem Q R K) (E : Env Q R)
    (D : kem.EK × kem.CT × K → Prog (Q ⊕ kem.CT) (Two R fun _ => Option K) Prop) : ℝ :=
  let game (real : Bool) := E.Pr do
    let k ← kem.keygen; let c ← kem.encaps k.1; let u ← sample (unif K)
    (D (k.1, c.1, if real then c.2 else u)).via fun
      | .inl y => call y
      | .inr y => if y = c.1 then pure none else some <$> kem.decaps k.2 y
  game true - game false
/-- Collision resistance: find two inputs with one value. -/
def collision {X Y : Type} (E : Env Q R) (h : X → Prog Q R Y) (B : Prog Q R (X × X)) : ℝ := E.Pr do
  let (x, x') ← B
  pure (x ≠ x' ∧ (← h x) = (← h x'))

end Common
