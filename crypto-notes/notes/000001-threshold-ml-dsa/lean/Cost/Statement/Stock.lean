import Cost.Statement.Programmed
import Common.Ladder.Statement.StockRules
/-! # Stock ML-DSA-65 from the lattice problems, with counted reductions

This is the security proof of ML-DSA-65's signer and verifier on ideal draws, with reductions that are programs of the step
machine. They simulate the signer without the key, program `H` through a table, and turn a forgery into a solution. The game
is that of `Common.Hardness`: `H` is a random oracle, the matrix, the key and the nonces are drawn and not derived from seeds,
`t₀` is shown, messages are formatted, and the signer stops after `L` passes. The forger enters the bound through `Gains`, so
it may be classical or may query `H` in superposition (`Common.Ladder.StockRulesSize` gives the sizes). The solvers for MLWE and
MSIS call `H` too. To read them as solvers of the plain problems, they make `H` themselves, and that step is not counted. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder
open Data (code)

/-- Each request for a signature and each output of the forger has at most `w` bits. -/
def Oracles.Short (O : Oracles) (B : Chosen (V := O.V)) (w : ℕ) : Prop := ∀ k,
  Law.Calls (fun x => x.isRight ∧ w < (code x).size) (B k) 0 ∧ Law.Spends (fun _ => false) (B k) 0 fun a _ => (code a).size ≤ w
/-- The steps of a reduction for `qs` requests and a forgery of at most `w` bits each, if each request runs all `L` passes of the signer's loop. -/
def Oracles.steps (O : Oracles) (L qs w : ℕ) : ℕ :=
  (qs + 1) * ((L + 2) * (2 ^ 30 + O.toll (2 ^ 11)) + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14))
/-- **ML-DSA-65 on ideal draws.** Three programs of at most `2^17` symbols turn each forger with `qs` requests into solvers for ML-DSA-65's
instances of MLWE, SelfTargetMSIS (with the two calls of the verifier) and MSIS. -/
def StockFromLattices : Prop := ∀ L < 2 ^ 32, ∃ M₁ M₂ M₃ : Reduction, M₁.size ≤ 2 ^ 17 ∧ M₂.size ≤ 2 ^ 17 ∧ M₃.size ≤ 2 ^ 17 ∧
  ∀ (O : Oracles) (ν : (z : O.Z) → PMF (O.V z)) (qs w : ℕ) (B : Chosen (V := O.V)), Sends Sum.isLeft B qs → O.Short B w →
    let W := World.romWith ν; let T := O.steps L qs w
    let e := W.mlwe65 (fun a t => O.runProgrammed _ Prop M₁ B (a, t)) + W.stmsis65 fun a t => O.runProgrammed _ _ M₂ B (a, t)
    O.RunsProgrammed Instance Prop M₁ B qs T ∧ O.RunsProgrammed Instance World.Target M₂ B qs T ∧
    O.RunsProgrammed (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) M₃ B qs T ∧ ∀ v : Gains, v.Bounds Sum.isLeft B →
      W.euf65 true L B ≤ stockBound v L qs e + 1 / 2 ^ 395 ∧
      W.suf65 true L B ≤ stockBound v L qs (e + W.msis65 (O.runProgrammed _ _ M₃ B)) + 1 / 2 ^ 395
/-- At 1,000 passes, `2^64` requests and a forgery of up to `2^20` bits each, answers of 2,050 bits and `2^20` steps for a permutation, the reductions
take under `2^104` steps, beside the price of each hash query that `Programs` states. -/
def StockSteps : Prop := ∀ O : Oracles, O.ρ = 2050 → O.g ≤ 2 ^ 20 → O.steps 1000 (2 ^ 64) (2 ^ 20) ≤ 2 ^ 104
end Cost.Ladder
