import Common.Ladder.Statement.Stock
import Common.Hops.Gains
/-! # The stock signer against quantum adversaries

The claims of `Statement/Stock` count the forger's calls of the hash. Here the only premise on these calls is `v.Bounds`:
what the forger gains in small games on oracles, three of which enter the bound. So the claims hold for classical forgers
with `Gains.counted` and for forgers that call the oracles in superposition with `Gains.quantum`
(`Witness.rulesAreMet`). Requests for signatures are classical. The reductions are the same. For a quantum forger they are quantum algorithms with its queries
(`Quantum.StockQuantum`), and each query reads the list of at most `qs` written points. The proof writes a
fresh value over the hash at the point of each attempt (adaptive reprogramming), then forgets the values at the points of
rejected attempts (one-way to hiding), and excludes a collision of `μ`. No step looks at the forger's calls. -/
noncomputable section
namespace Common.Ladder
open Classical

/-- The bound on a probability that one step in root form gives: `√p ≤ √(p' + e) + x`. -/
def grow (x e p : ℝ) : ℝ := (√(p + e) + x) ^ 2
/-- The bound on forgery against a signer with `L` passes and `qs` requests, for a regular matrix, where `p` bounds the
success of the reductions. There are `m` attempts, and the games make `n` calls of their own. The term `2^-512` is for a
public key that begins with its own hash. -/
def stockBound (v : Gains) (L qs : ℕ) (p : ℝ) : ℝ :=
  let n := (2 * L + 3) * qs + 7; let m := L * qs; let ε : ℝ := 1 / 2 ^ 6142
  grow (v.freshX 1 n m ε) (v.freshE 1 n m ε)
    (grow (v.hideX 1 n (m * ε)) (v.hideE 1 n (m * ε)) (p + v.collide 1 n (1 / 2 ^ 512) + 1 / 2 ^ 512))
/-- **Chosen messages add nothing, by rules on oracles.** The seed and the matrix have any distribution `μ`, and keys have
coefficients in `[-4, 4]`. For a fixed ExpandA, that `irregular` is small is an assumption on it. The side oracles have
countably many answers, so that their tables can be fixed. -/
def ChosenMessageRules : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
  (μ : PMF (Rho × Mat)) (χ : PMF Pair) (L qs : ℕ) (B : Chosen (V := V)) (v : Gains),
  (∀ s ∈ χ.support, size s.1 ≤ 4 ∧ size s.2 ≤ 4) → v.Bounds Sum.isLeft B → Sends Sum.isLeft B qs →
  let W : World := { World.romWith ν with matrix := sample μ }; let F : KeyOnly W := toKeyOnly ν L B
  let irregular := (μ.toOuterMeasure {a | 1 < Regularity.fine a.2}).toReal
  (W.mldsa true χ L 55).euf W.env B ≤ stockBound v L qs (W.nma true χ 55 F) + irregular ∧
  (W.mldsa true χ L 55).suf W.env B ≤ stockBound v L qs (W.nma true χ 55 F + W.msis65 (toMsisStrong ν χ L B)) + irregular
/-- **ML-DSA-65 on ideal draws from the lattice problems,** for classical and quantum forgers alike. -/
def StockFromLatticesRules : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
  (L qs : ℕ) (B : Chosen (V := V)) (v : Gains), v.Bounds Sum.isLeft B → Sends Sum.isLeft B qs →
  let W := World.romWith ν; let F := toKeyOnly ν L B
  let p := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
  W.euf65 true L B ≤ stockBound v L qs p + 1 / 2 ^ 395 ∧
  W.suf65 true L B ≤ stockBound v L qs (p + W.msis65 (toMsisStrong ν Stock.key L B)) + 1 / 2 ^ 395
/-- The loss for `2^64` signatures with 1,000 passes. With `2^128` classical calls it adds under `2^-255`. With `2^100` quantum
calls in sequence and `2^64` classical ones it adds under `2^-208`, beside a factor of `1 + 2^-100`. Calls of all
oracles count. The collision term is cubic in the quantum calls: `2^-125` at `2^128` calls, and 1 at `2^170`. -/
def StockRulesSize : Prop := ∀ p : ℝ, 0 ≤ p →
  stockBound (.counted (2 ^ 128)) 1000 (2 ^ 64) p ≤ p + 1 / 2 ^ 255 ∧
  stockBound (.quantum (2 ^ 100) (2 ^ 100) (2 ^ 64)) 1000 (2 ^ 64) p ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 208
end Common.Ladder
