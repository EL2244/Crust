import Common.Hardness
/-! # SelfTargetMSIS: from the standard's two hash calls to the published problem

FIPS 204 derives the challenge in two steps, `c~ = H(μ ‖ w₁)` and `c = SampleInBall(c~)`, with one hash function. The
published problem has one oracle from `(μ, w)` to challenges. A solver for the first form gives one for the second, up
to a collision among values of `c~`. The reduction keeps a table of the hash, so the claim is on classical solvers. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
/-- `2 γ₂ w₁`. -/
def spread (w1 : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => (523776 * (w1 k).val : Fq)
/-- Reads an input of the hash as 64 bytes `μ` followed by the encoding of some `w₁`, if it has that form. Each string of
832 bytes has it: take 64 bytes, and unpack the rest. -/
def parse (x : Bytes) : Option (Bytes × Vec 6 (ZMod 16)) :=
  if h : ∃ y : Bytes × Vec 6 (ZMod 16), y.1.length = 64 ∧ x = y.1 ++ w1Encode y.2 then some (choose h) else none
/-- A program whose calls go to the one oracle of the published problem. -/
abbrev One := Prog (Bytes × Vec 6 Fq) fun _ => Fin 256 → ℤ
/-- Simulates `H` by a table. At a new input `μ ‖ w₁` it draws the answer, asks the oracle for the challenge `c` at
`(μ, 2 γ₂ w₁)`, and gives the input `c~`, if it is new, an answer that SampleInBall maps to `c`. This draw is exact. Such an answer can be made by undoing
the 49 swaps of SampleInBall from the last to the first, each at a uniform place among the nonzero ones, and filling in rejected bytes.
`Quantum/Lift/Statement/BallInverse` has this program, which is within `2^-400` of the exact draw for a challenge of weight 49. -/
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
      pure (o, update (update T (take 48 o) ((T (take 48 o)).getD o')) x o)
/-- The solver for the published problem. -/
def toOne (B : Rho × Mat → Vec 6 Fq → P World.Target) (A : Mat) (t : Vec 6 Fq) :
    One (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) := do
  let rho ← sample (unif Rho)
  let ((mu, w1, z), T) ← (B (rho, A) (-t)).serve merged fun _ => none
  let ((_, c), _) ← (challengeOf call mu w1).serve merged T
  pure (mu, spread w1 - (A.app z + scale c t), z, c)
/-- **One oracle.** For a solver with at most `n` calls of the hash. -/
def OneOracle : Prop := ∀ (ζ n : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target), 1 ≤ ζ →
  (∀ a t, (B a t).Calls (fun _ => true) n) →
  World.rom.stmsis ζ ζ B ≤ stmsisOne ballLaw ζ (toOne B) + (n + 2) ^ 2 / 2 ^ 384 ∧
  ∀ A t, (toOne B A t).Calls (fun _ => true) (n + 2)
/-- The uniform distribution on the challenges of weight 49. -/
def uniformBall : PMF (Fin 256 → ℤ) := if h : Ball.Nonempty then PMF.uniformOfFinset Ball h else pure 0
/-- The published instance under ML-DSA-65 (ePrint 2017/916, equations 21 and 22). -/
abbrev stmsisPublished := stmsisOne uniformBall 724481
/-- SampleInBall on 256 uniform bytes gives a uniform challenge of weight 49, unless the bytes run out. There are at least
`2^225` such challenges, and the oracle of the published problem may be taken uniform on them. -/
def UniformBall : Prop := statDist ballLaw uniformBall ≤ 1 / 2 ^ 400 ∧ 2 ^ 225 ≤ #Ball ∧
  (∀ o, (∀ k, (sampleInBall o k).natAbs ≤ 1) ∧ ∑ k, (sampleInBall o k).natAbs ≤ 49) ∧
  ∀ (ζ n : ℕ) B, (∀ A t, (B A t).Calls (fun _ => true) n) →
    stmsisOne ballLaw ζ B ≤ stmsisOne uniformBall ζ B + (n + 1) / 2 ^ 400
end Common.Ladder
