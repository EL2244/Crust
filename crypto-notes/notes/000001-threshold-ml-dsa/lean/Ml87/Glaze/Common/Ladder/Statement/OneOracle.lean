import Ml87.Glaze.Common.Hardness
-- A copy of `Common.Ladder.Statement.OneOracle` at the constants of ML-DSA-87, with the published problem from `Common.Hardness`.
/-! # SelfTargetMSIS: from the standard's two hash calls to the published problem

FIPS 204 derives the challenge in two steps, `c~ = H(μ ‖ w₁)` and `c = SampleInBall(c~)`, with one hash function. The
published problem has one oracle from `(μ, w)` to challenges. A solver for the first form gives one for the second, up
to a collision among values of `c~`, which has 64 bytes. The reduction keeps a table of the hash, so the claims are on classical solvers. The hash is a
random oracle, and the matrix is uniform. Calls are counted on the branches of positive probability, for any answers (`Law.Calls`), as the claims on Glaze's forgers count
them. The source counts them on all branches, and reaches this count by a further step. Running time and the size of the table (two entries of 256 bytes for a call) are not counted.
One draw of the reduction is exact and has no program here (`merged`). -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
/-- SelfTargetMSIS in its published form (ePrint 2017/916, section 4.5.1, which allows calls in superposition; ePrint
2023/246, Definition 4), with one random oracle `H'` from a message and a vector to challenges of the distribution `κ`. For uniform `A` and `t`, find `μ` and
`y = (u, z, c)` with `‖y‖∞ ≤ ζ` and `H'(μ, [I | A | t] y) = c`. -/
def stmsisOne (κ : PMF (Fin 256 → ℤ)) (ζ : ℕ) (B : Mat → Vec 8 Fq →
    Prog (Bytes × Vec 8 Fq) (fun _ => Fin 256 → ℤ) (Bytes × Vec 8 Fq × Vec 7 Fq × (Fin 256 → ℤ))) : ℝ :=
  (Env.random fun _ => κ).Pr do
    let A ← sample (unif Mat); let t ← sample (unif (Vec 8 Fq)); let (mu, u, z, c) ← B A t
    pure (size (centred u) ≤ ζ ∧ size (centred z) ≤ ζ ∧ size c ≤ ζ ∧ (← call (mu, u + A.app z + scale c t)) = c)
/-- `2 γ₂ w₁`. -/
def spread (w1 : Vec 8 (ZMod 16)) : Vec 8 Fq := fun k => (523776 * (w1 k).val : Fq)
/-- Reads an input of the hash as 64 bytes `μ` followed by the encoding of some `w₁`, if it has that form. Each string of
1,088 bytes has it: take 64 bytes, and unpack the rest. -/
def parse (x : Bytes) : Option (Bytes × Vec 8 (ZMod 16)) :=
  if h : ∃ y : Bytes × Vec 8 (ZMod 16), y.1.length = 64 ∧ x = y.1 ++ w1Encode y.2 then some (choose h) else none
/-- A program whose calls go to the one oracle of the published problem. -/
abbrev One := Prog (Bytes × Vec 8 Fq) fun _ => Fin 256 → ℤ
/-- Simulates `H` by a table. At a new input `μ ‖ w₁` it draws the answer, asks the oracle for the challenge `c` at
`(μ, 2 γ₂ w₁)`, and gives the input `c~`, if it is new, an answer that SampleInBall maps to `c`. This draw is exact. It conditions on an event of chance about `2⁻²⁵⁷`,
so plain rejection would cost as much as a generic attack. By reading, it can be made by undoing the 60 steps of SampleInBall from the last to the first, where each step picks its place uniformly among the nonzero ones, by placing
rejected bytes as in one fresh run that ends, and by drawing the 4 spare sign bits and the unread bytes. No program or claim holds this recipe. -/
def merged (x : Bytes) (T : Bytes → Option Out) : One (Out × (Bytes → Option Out)) :=
  match T x with
  | some o => pure (o, T)
  | none => do
    let o ← sample (unif Out)
    match parse x with
    | none => pure (o, update T x o)
    | some (mu, w1) =>
      let c ← call (mu, spread w1)
      let o' ← sample (given (unif Out) (sampleInBall · = c))
      pure (o, update (update T (take 64 o) ((T (take 64 o)).getD o')) x o)
/-- The solver for the published problem. -/
def toOne (B : Rho × Mat → Vec 8 Fq → P World.Target) (A : Mat) (t : Vec 8 Fq) :
    One (Bytes × Vec 8 Fq × Vec 7 Fq × (Fin 256 → ℤ)) := do
  let rho ← sample (unif Rho)
  let ((mu, w1, z), T) ← (B (rho, A) (-t)).serve merged fun _ => none
  let ((_, c), _) ← (challengeOf call mu w1).serve merged T
  pure (mu, spread w1 - (A.app z + scale c t), z, c)
/-- **One oracle.** This holds for a solver with at most `n` calls of the hash. The answers of the one oracle have the distribution of SampleInBall on 256 uniform bytes. -/
def OneOracle : Prop := ∀ (ζ n : ℕ) (B : Rho × Mat → Vec 8 Fq → P World.Target), 1 ≤ ζ →
  (∀ a t, Law.Calls (fun _ => true) (B a t) n) →
  World.rom.stmsis ζ ζ B ≤ stmsisOne ballLaw ζ (toOne B) + (n + 2) ^ 2 / 2 ^ 512 ∧
  ∀ A t, Law.Calls (fun _ => true) (toOne B A t) (n + 2)
/-- The uniform distribution on the challenges of weight 60. -/
def uniformBall : PMF (Fin 256 → ℤ) := if h : Ball.Nonempty then PMF.uniformOfFinset Ball h else pure 0
/-- The published instance at the shape and the bound of ML-DSA-87 (ePrint 2017/916, equation 22, read at the parameters of ML-DSA-87). -/
abbrev stmsisPublished := stmsisOne uniformBall 769537
/-- SampleInBall on 256 uniform bytes gives a uniform challenge of weight 60, unless the bytes run out. There are at least
`2^256` such challenges, and the oracle of the published problem may be taken uniform on them. -/
def UniformBall : Prop := statDist ballLaw uniformBall ≤ 1 / 2 ^ 331 ∧ 2 ^ 256 ≤ #Ball ∧
  (∀ o, (∀ k, (sampleInBall o k).natAbs ≤ 1) ∧ ∑ k, (sampleInBall o k).natAbs ≤ 60) ∧
  ∀ (ζ n : ℕ) B, (∀ A t, Law.Calls (fun _ => true) (B A t) n) →
    stmsisOne ballLaw ζ B ≤ stmsisOne uniformBall ζ B + (n + 1) / 2 ^ 331
/-- The price of the published form, for a solver with `n` calls of the hash. It is near `2^-267` at `2^64` calls, `2^-203` at `2^128` and `2^-150.4` at `2^180`, and
it reaches 1 at `2^256`. The second term is for the 256 bytes that SampleInBall reads here, and it is the larger one below `2^181` calls. It moves the oracle of the problem alone.
The verifier of a game keeps the cap, and the step to a verifier that reads on costs about `q/2^331` more for `q` calls, which no bound includes. -/
def oracleLoss (n : ℕ) : ℝ := (n + 2) ^ 2 / 2 ^ 512 + (n + 3) / 2 ^ 331
/-- **The published form.** A solver of ML-DSA-87's form with two calls gives a solver of the published form, whose oracle is uniform on the challenges of weight 60. -/
def Published : Prop := (∀ (n : ℕ) (B : Rho × Mat → Vec 8 Fq → P World.Target), (∀ a t, Law.Calls (fun _ => true) (B a t) n) →
    World.rom.stmsis87 B ≤ stmsisPublished (toOne B) + oracleLoss n ∧ ∀ A t, Law.Calls (fun _ => true) (toOne B A t) (n + 2)) ∧
  oracleLoss (2 ^ 181) ≤ 1 / 2 ^ 148
end Common.Ladder
